# Synthetic determinism, exact disintegration (conditionals), conditional independence,
# and graphical d-separation on wiring diagrams and directed acyclic graphs
# (Fritz 2020, §§10–12; Koller & Friedman 2009, Algorithm 3.1).

using Catlab.WiringDiagrams: WiringDiagram, box, box_ids, wires, input_id, output_id,
    input_ports, output_ports

function _cond_eltype(::Type{S}) where {S <: Real}
    S <: Rational && return S
    S <: Bool && return Rational{Int}
    S <: Integer && return Rational{promote_type(S, Int)}
    return float(S)
end

function _check_kernel_entries(k::FiniteKernel, atol::Real)
    for ci in CartesianIndices(k.table)
        v = k.table[ci]
        isfinite(v) ||
            throw(
            KernelEntryError(
                "entry of kernel $(k.dom) → $(k.codom) is not finite",
                ci, v
            )
        )
        v < -atol &&
            throw(
            KernelEntryError(
                "entry of kernel $(k.dom) → $(k.codom) is negative",
                ci, v
            )
        )
    end
    return nothing
end

function _resolve_single_axis(space::FiniteSpace, idx::Integer, op::AbstractString)
    nc = ndims(space)
    1 <= idx <= nc ||
        throw(ArgumentError("$op: output axis position $idx out of range 1:$nc"))
    return Int(idx)
end

function _resolve_single_axis(space::FiniteSpace, name::Symbol, op::AbstractString)
    matches = findall(a -> a.name == name, space.axes)
    length(matches) == 1 ||
        throw(ArgumentError("$op: output axis $(repr(name)) must occur exactly once in $(axis_names(space)), found $(length(matches))"))
    return only(matches)
end

function _resolve_single_axis(::FiniteSpace, x, op::AbstractString)
    return throw(ArgumentError("$op: axis specification must be an Integer or Symbol, got $(typeof(x))"))
end

function _resolve_axes(space::FiniteSpace, spec::Union{Integer, Symbol}, op::AbstractString)
    return Int[_resolve_single_axis(space, spec, op)]
end

function _resolve_axes(
        space::FiniteSpace, spec::Union{AbstractVector, Tuple},
        op::AbstractString
    )
    resolved = Int[_resolve_single_axis(space, s, op) for s in spec]
    allunique(resolved) ||
        throw(ArgumentError("$op: duplicate output axis in specification $(collect(spec))"))
    return resolved
end

function _resolve_axes(::FiniteSpace, spec, op::AbstractString)
    return throw(ArgumentError("$op: expected an axis index, Symbol, vector or tuple, got $(typeof(spec))"))
end

# ------------------------------------------------------------------ synthetic determinism

"""
    is_deterministic(f::FiniteKernel; atol=1e-12) -> Bool
    is_deterministic(expr::FreeMarkovCategory.Hom, env::AbstractDict; atol=1e-12) -> Bool

Verify the synthetic Markov-category determinism axiom [Fritz2020](@cite) (§10): a morphism
`f : X → Y` is deterministic iff it is stochastic and commutes with copying,

    f ⋅ Δ(Y) == Δ(X) ⋅ (f ⊗ f).

The second form evaluates a [`FreeMarkovCategory`](@ref) morphism expression in **FinStoch**
via [`evaluate`](@ref) and checks the same copy-commutation axiom on the resulting kernel.
"""
function is_deterministic(f::FiniteKernel{T}; atol::Real = 1.0e-12) where {T}
    is_stochastic(f; atol) || return false
    X, Y = dom(f), codom(f)
    nx, ny = length(X), length(Y)
    if big(ny) * big(ny) * big(nx) <= 10_000_000
        lhs = compose_kernel(f, copy_kernel(T, Y))
        rhs = compose_kernel(copy_kernel(T, X), tensor_kernel(f, f))
        return all(abs(a - b) <= atol for (a, b) in zip(lhs.table, rhs.table))
    end
    M = kernel_matrix(f)
    for x in 1:nx, y1 in 1:ny, y2 in 1:ny
        lhs_val = y1 == y2 ? M[y1, x] : zero(T)
        rhs_val = M[y1, x] * M[y2, x]
        abs(lhs_val - rhs_val) <= atol || return false
    end
    return true
end

function is_deterministic(expr::FreeMarkovCategory.Hom, env::AbstractDict; atol::Real = 1.0e-12)
    return is_deterministic(evaluate(expr, env); atol)
end

# ------------------------------------------------------------------ disintegration / conditionals

"""
    disintegrate(joint::FiniteKernel, given_axes; atol=1e-12) -> NamedTuple

Exact disintegration (conditional) of a morphism `joint : A → W` along the subset of output
axes `given_axes` [Fritz2020](@cite) (§11).

Splits the codomain `W` into `X` (the axes named by `given_axes`, in the given order) and
`Y` (the remaining output axes, in their original order), and returns a named tuple
`(; marginal, conditional, verified)`:

- `marginal::FiniteKernel`: the marginal `p_X : A → X` obtained by summing out `Y`.
- `conditional::FiniteKernel`: a stochastic conditional kernel `k : A ⊗ X → Y` such that
  for every `(a, x)` with `p_X(x | a) > 0`, `k(y | a, x) = joint(x, y | a) / p_X(x | a)`.
  On zero-measure columns (`p_X(x | a) == 0`), `k` uses the well-defined uniform fallback
  `1 / length(Y)` so that `k` is always a valid stochastic kernel.
- `verified::Bool`: whether the categorical disintegration equation
  `Δ_A ⋅ (id_A ⊗ p_X) ⋅ (id_A ⊗ Δ_X) ⋅ (σ_{A,X} ⊗ id_X) ⋅ (id_X ⊗ k) ≈ joint` (up to the
  output-axis permutation placing `X` before `Y`) holds within `atol`. For a state `A = I`,
  this simplifies to `p_X ⋅ Δ_X ⋅ (id_X ⊗ k) ≈ joint`.

When `joint` has `Integer` or `Rational` entries, both `marginal` and `conditional` preserve
exact `Rational` arithmetic. `given_axes` may be an `Integer`, a `Symbol`, or a vector/tuple
of indices or names (empty for `X = I`).
"""
function disintegrate(joint::FiniteKernel{S}, given_axes; atol::Real = 1.0e-12) where {S}
    _check_kernel_entries(joint, atol)
    nc = ndims(joint.codom)
    nd = ndims(joint.dom)
    given_idx = _resolve_axes(joint.codom, given_axes, "disintegrate")
    other_idx = Int[i for i in 1:nc if !(i in given_idx)]

    A = joint.dom
    X = FiniteSpace(joint.codom.axes[given_idx])
    Y = FiniteSpace(joint.codom.axes[other_idx])
    T = _cond_eltype(S)

    out_perm = vcat(given_idx, other_idx)
    full_perm = Tuple(vcat(out_perm, collect((nc + 1):(nc + nd))))
    J_perm = permutedims(T.(joint.table), full_perm)

    nx, ny, na = length(X), length(Y), length(A)
    J_xya = reshape(J_perm, nx, ny, na)

    M_xa = Matrix{T}(undef, nx, na)
    K_yax = Array{T, 3}(undef, ny, na, nx)
    unif = one(T) / ny

    for a in 1:na, x in 1:nx
        m_raw = zero(T)
        m_clamped = zero(T)
        for y in 1:ny
            v = J_xya[x, y, a]
            m_raw += v
            m_clamped += (T <: AbstractFloat && v < zero(T)) ? zero(T) : v
        end
        M_xa[x, a] = m_raw
        if m_clamped > zero(T)
            for y in 1:ny
                v = J_xya[x, y, a]
                vc = (T <: AbstractFloat && v < zero(T)) ? zero(T) : v
                K_yax[y, a, x] = vc / m_clamped
            end
        else
            for y in 1:ny
                K_yax[y, a, x] = unif
            end
        end
    end

    p_X = FiniteKernel(A, X, reshape(M_xa, (size(X)..., size(A)...)); check = false)
    k = FiniteKernel(
        tensor_space(A, X), Y,
        reshape(K_yax, (size(Y)..., size(A)..., size(X)...)); check = false
    )

    # Verify the exact categorical disintegration equation.
    if big(na)^2 * big(nx)^2 <= 1_000_000
        step1 = copy_kernel(T, A)
        step2 = tensor_kernel(identity_kernel(T, A), p_X)
        step3 = tensor_kernel(identity_kernel(T, A), copy_kernel(T, X))
        step4 = tensor_kernel(swap_kernel(T, A, X), identity_kernel(T, X))
        step5 = tensor_kernel(identity_kernel(T, X), k)
        recon_xy = compose_kernel(step1, step2, step3, step4, step5)
        recon_perm = recon_xy.table
    else
        R_xya = Array{T, 3}(undef, nx, ny, na)
        for a in 1:na, y in 1:ny, x in 1:nx
            R_xya[x, y, a] = M_xa[x, a] * K_yax[y, a, x]
        end
        recon_perm = reshape(R_xya, (size(X)..., size(Y)..., size(A)...))
    end

    inv_out = invperm(out_perm)
    inv_full = Tuple(vcat(inv_out, collect((nc + 1):(nc + nd))))
    recon = permutedims(recon_perm, inv_full)
    tol_check = T <: Rational ? zero(T) : atol
    verified = all(
        abs(a - b) <= max(tol_check, atol)
            for (a, b) in zip(recon, T.(joint.table))
    ) &&
        is_stochastic(p_X; atol = max(atol, DEFAULT_ATOL)) &&
        is_stochastic(k; atol = max(atol, DEFAULT_ATOL))

    return (; marginal = p_X, conditional = k, verified)
end

"""
    conditional_kernel(joint::FiniteKernel, given_axes; atol=1e-12) -> FiniteKernel

Convenience wrapper returning the conditional kernel `k : A ⊗ X → Y` from
[`disintegrate`](@ref)`(joint, given_axes; atol)`.
"""
function conditional_kernel(joint::FiniteKernel, given_axes; atol::Real = 1.0e-12)
    return disintegrate(joint, given_axes; atol).conditional
end

# ------------------------------------------------------------------ conditional independence

"""
    is_conditionally_independent(joint::FiniteKernel, X_axes, Y_axes, Z_axes=Int[];
                                 atol=1e-10) -> Bool

Check the Markov-category conditional independence axiom `X ⊥ Y | Z` [Fritz2020](@cite)
(§12) on the joint state or kernel `joint : A → W`.

Marginalises `joint` onto `X ⊗ Y ⊗ Z`, disintegrates `X` given `(A, Z)` and `Y` given
`(A, Z)`, and verifies the exact categorical factorisation

    p_{XYZ} ≈ p_Z ⋅ Δ_Z^{(3)} ⋅ (p_{X|Z} ⊗ p_{Y|Z} ⊗ id_Z)

(or its parametrised analogue with input `A`) within `atol`, equivalently
`p(x, y, z | a) = p(x | a, z) p(y | a, z) p(z | a)` for all `(a, x, y, z)`. When `Z_axes`
is empty, checks unconditional independence `p_{XY} ≈ p_X ⊗ p_Y`.

`X_axes`, `Y_axes` and `Z_axes` must resolve to pairwise disjoint subsets of the output
axes of `joint` (specified as indices, `Symbol`s, vectors or tuples).
"""
function is_conditionally_independent(
        joint::FiniteKernel{S}, X_axes, Y_axes,
        Z_axes = Int[]; atol::Real = 1.0e-10
    ) where {S}
    _check_kernel_entries(joint, atol)
    x_idx = _resolve_axes(joint.codom, X_axes, "is_conditionally_independent")
    y_idx = _resolve_axes(joint.codom, Y_axes, "is_conditionally_independent")
    z_idx = _resolve_axes(joint.codom, Z_axes, "is_conditionally_independent")

    if !isempty(intersect(x_idx, y_idx)) || !isempty(intersect(x_idx, z_idx)) ||
            !isempty(intersect(y_idx, z_idx))
        throw(ArgumentError("is_conditionally_independent: X_axes, Y_axes, and Z_axes must be pairwise disjoint"))
    end
    (isempty(x_idx) || isempty(y_idx)) && return true

    p_XYZ = marginal(joint, vcat(x_idx, y_idx, z_idx))
    p_XZ = marginal(joint, vcat(x_idx, z_idx))
    p_YZ = marginal(joint, vcat(y_idx, z_idx))

    nx_axes, ny_axes, nz_axes = length(x_idx), length(y_idx), length(z_idx)
    dis_xz = disintegrate(p_XZ, collect((nx_axes + 1):(nx_axes + nz_axes)); atol)
    dis_yz = disintegrate(p_YZ, collect((ny_axes + 1):(ny_axes + nz_axes)); atol)

    p_Z = dis_xz.marginal
    p_X_given_AZ = dis_xz.conditional
    p_Y_given_AZ = dis_yz.conditional

    T = _cond_eltype(S)
    A = joint.dom
    X = FiniteSpace(joint.codom.axes[x_idx])
    Y = FiniteSpace(joint.codom.axes[y_idx])
    Z = FiniteSpace(joint.codom.axes[z_idx])
    AZ = tensor_space(A, Z)

    if big(length(AZ))^3 <= 1_000_000
        init_az = compose_kernel(
            copy_kernel(T, A),
            tensor_kernel(identity_kernel(T, A), p_Z)
        )
        dup_az = compose_kernel(
            copy_kernel(T, AZ),
            tensor_kernel(
                copy_kernel(T, AZ),
                tensor_kernel(
                    discard_kernel(T, A),
                    identity_kernel(T, Z)
                )
            )
        )
        recon = compose_kernel(
            init_az, dup_az,
            tensor_kernel(
                p_X_given_AZ, p_Y_given_AZ,
                identity_kernel(T, Z)
            )
        )
        recon_table = recon.table
    else
        nx, ny, nz, na = length(X), length(Y), length(Z), length(A)
        P_za = reshape(p_Z.table, nz, na)
        K_xaz = reshape(p_X_given_AZ.table, nx, na, nz)
        K_yaz = reshape(p_Y_given_AZ.table, ny, na, nz)
        R = Array{T, 4}(undef, nx, ny, nz, na)
        for a in 1:na, z in 1:nz, y in 1:ny, x in 1:nx
            R[x, y, z, a] = P_za[z, a] * K_xaz[x, a, z] * K_yaz[y, a, z]
        end
        recon_table = reshape(R, (size(X)..., size(Y)..., size(Z)..., size(A)...))
    end

    target = T.(p_XYZ.table)
    return all(abs(a - b) <= atol for (a, b) in zip(recon_table, target))
end

# ------------------------------------------------------------------ graphical d-separation

function _check_acyclic(nodes, parents, children)
    V = eltype(nodes)
    indeg = Dict{V, Int}(v => length(parents[v]) for v in nodes)
    queue = V[v for v in nodes if indeg[v] == 0]
    visited = 0
    head = 1
    while head <= length(queue)
        v = queue[head]
        head += 1
        visited += 1
        for c in children[v]
            indeg[c] -= 1
            indeg[c] == 0 && push!(queue, c)
        end
    end
    visited == length(nodes) ||
        throw(ArgumentError("d_separated requires a directed acyclic graph (cycle detected)"))
    return nothing
end

# Exact Bayes-ball / Koller & Friedman Algorithm 3.1 (Reachable active trails).
function _d_separated_dag(
        nodes::Vector{V}, parents::Dict{V, Vector{V}},
        children::Dict{V, Vector{V}}, X_set::Set{V}, Y_set::Set{V},
        Z_set::Set{V}
    ) where {V}
    _check_acyclic(nodes, parents, children)
    X_eff = setdiff(X_set, Z_set)
    Y_eff = setdiff(Y_set, Z_set)
    (isempty(X_eff) || isempty(Y_eff)) && return true
    isempty(intersect(X_eff, Y_eff)) || return false

    # Phase I: ancestors of Z (including Z itself).
    ancestors_Z = Set{V}()
    stack = collect(Z_set)
    while !isempty(stack)
        v = pop!(stack)
        v in ancestors_Z && continue
        push!(ancestors_Z, v)
        for p in parents[v]
            p in ancestors_Z || push!(stack, p)
        end
    end

    # Phase II: active-trail BFS over (node, direction ∈ {:up, :down}).
    queue = Tuple{V, Symbol}[(x, :up) for x in X_eff]
    visited = Set{Tuple{V, Symbol}}()
    head = 1
    while head <= length(queue)
        v, dir = queue[head]
        head += 1
        (v, dir) in visited && continue
        push!(visited, (v, dir))
        if !(v in Z_set) && (v in Y_eff)
            return false
        end
        if dir === :up && !(v in Z_set)
            for p in parents[v]
                (p, :up) in visited || push!(queue, (p, :up))
            end
            for c in children[v]
                (c, :down) in visited || push!(queue, (c, :down))
            end
        elseif dir === :down
            if !(v in Z_set)
                for c in children[v]
                    (c, :down) in visited || push!(queue, (c, :down))
                end
            end
            if v in ancestors_Z
                for p in parents[v]
                    (p, :up) in visited || push!(queue, (p, :up))
                end
            end
        end
    end
    return true
end

_as_node_list(x::Union{AbstractVector, AbstractSet, Tuple}) = collect(x)
_as_node_list(x) = [x]

function _build_dag_from_edges(edge_pairs, extra_nodes)
    nodes_set = Set{Any}(extra_nodes)
    for (u, v) in edge_pairs
        push!(nodes_set, u)
        push!(nodes_set, v)
    end
    nodes = collect(nodes_set)
    parents = Dict{Any, Vector{Any}}(v => Any[] for v in nodes)
    children = Dict{Any, Vector{Any}}(v => Any[] for v in nodes)
    for (u, v) in edge_pairs
        v in children[u] || push!(children[u], v)
        u in parents[v] || push!(parents[v], u)
    end
    return nodes, parents, children
end

"""
    d_separated(wd::WiringDiagram, X, Y, Z=Symbol[]) -> Bool
    d_separated(edges::AbstractVector{<:Pair}, X, Y, Z=()) -> Bool
    d_separated(edges::AbstractVector{<:Tuple{Any,Any}}, X, Y, Z=()) -> Bool
    d_separated(adj::AbstractDict, X, Y, Z=()) -> Bool
    d_separated(adj::AbstractMatrix, X, Y, Z=Int[]) -> Bool

Exact Bayes-ball / active-trail d-separation test on a Catlab `WiringDiagram` (such as one
built by `to_wiring_diagram` from a [`FreeMarkovCategory`](@ref) expression) or on a
directed acyclic graph given as:

- a vector of directed edges `u => v` or `(u, v)`,
- an adjacency dictionary mapping each node to its iterable of children, or
- a square adjacency matrix `A` where `A[u, v] != 0` encodes a directed edge `u → v`.

Returns `true` iff every trail between `X` and `Y` is blocked by the conditioning set `Z`.
`X`, `Y` and `Z` may each be a single node or a collection (vector, set or tuple) of nodes.
Throws `ArgumentError` if the graph contains a directed cycle or references an unknown node.

On a `WiringDiagram`, each outer input port and each box output port represents a random
variable (wires out of the same port are copies of the same variable; multi-output boxes
introduce a latent mechanism parent shared by their outputs). `Symbol` arguments resolve
against outer output port names, outer input port names, or box names; `Integer` arguments
index outer output ports (or box IDs if the diagram has no outer output ports).
"""
function d_separated(edges::AbstractVector{<:Pair}, X, Y, Z = ())
    xs, ys, zs = _as_node_list(X), _as_node_list(Y), _as_node_list(Z)
    pairs = [(first(e), last(e)) for e in edges]
    nodes, parents, children = _build_dag_from_edges(pairs, vcat(xs, ys, zs))
    return _d_separated_dag(
        nodes, parents, children, Set{Any}(xs), Set{Any}(ys),
        Set{Any}(zs)
    )
end

function d_separated(edges::AbstractVector{<:Tuple{Any, Any}}, X, Y, Z = ())
    xs, ys, zs = _as_node_list(X), _as_node_list(Y), _as_node_list(Z)
    nodes, parents, children = _build_dag_from_edges(edges, vcat(xs, ys, zs))
    return _d_separated_dag(
        nodes, parents, children, Set{Any}(xs), Set{Any}(ys),
        Set{Any}(zs)
    )
end

function d_separated(adj::AbstractDict, X, Y, Z = ())
    xs, ys, zs = _as_node_list(X), _as_node_list(Y), _as_node_list(Z)
    nodes_set = Set{Any}(keys(adj))
    edge_pairs = Tuple{Any, Any}[]
    for (u, cs) in adj
        for v in cs
            push!(nodes_set, v)
            push!(edge_pairs, (u, v))
        end
    end
    for v in vcat(xs, ys, zs)
        v in nodes_set ||
            throw(ArgumentError("d_separated: unknown node $(repr(v)) not in adjacency dictionary"))
    end
    nodes, parents, children = _build_dag_from_edges(edge_pairs, collect(nodes_set))
    return _d_separated_dag(
        nodes, parents, children, Set{Any}(xs), Set{Any}(ys),
        Set{Any}(zs)
    )
end

function d_separated(adj::AbstractMatrix, X, Y, Z = Int[])
    n, m = size(adj)
    n == m ||
        throw(ArgumentError("d_separated: adjacency matrix must be square, got $(size(adj))"))
    xs = Int[Int(v) for v in _as_node_list(X)]
    ys = Int[Int(v) for v in _as_node_list(Y)]
    zs = Int[Int(v) for v in _as_node_list(Z)]
    for v in vcat(xs, ys, zs)
        1 <= v <= n ||
            throw(ArgumentError("d_separated: node index $v out of range 1:$n"))
    end
    nodes = collect(1:n)
    parents = Dict{Int, Vector{Int}}(i => Int[] for i in 1:n)
    children = Dict{Int, Vector{Int}}(i => Int[] for i in 1:n)
    for u in 1:n, v in 1:n
        if !iszero(adj[u, v])
            push!(children[u], v)
            push!(parents[v], u)
        end
    end
    return _d_separated_dag(
        nodes, parents, children, Set{Int}(xs), Set{Int}(ys),
        Set{Int}(zs)
    )
end

function _wiring_diagram_dag(wd::WiringDiagram)
    in_id = input_id(wd)
    out_id = output_id(wd)
    in_ports = input_ports(wd)
    out_ports = output_ports(wd)
    bids = collect(box_ids(wd))

    # Nodes are tagged tuples: (:port, box_or_in_id, port_idx) for wire sources, and
    # (:latent, b) for boxes with 0 or ≥ 2 outputs (sharing randomness across outputs).
    nodes = Any[]
    parents = Dict{Any, Vector{Any}}()
    children = Dict{Any, Vector{Any}}()
    add_node!(v) =
    if !haskey(parents, v)
        push!(nodes, v)
        parents[v] = Any[]
        children[v] = Any[]
    end
    add_edge!(u, v) = begin
        add_node!(u)
        add_node!(v)
        v in children[u] || push!(children[u], v)
        u in parents[v] || push!(parents[v], u)
    end

    for j in eachindex(in_ports)
        add_node!((:port, in_id, j))
    end

    box_out_count = Dict{Int, Int}()
    for b in bids
        n_out = length(output_ports(wd, b))
        box_out_count[b] = n_out
        if n_out == 1
            add_node!((:port, b, 1))
        else
            add_node!((:latent, b))
            for p in 1:n_out
                add_edge!((:latent, b), (:port, b, p))
            end
        end
    end

    # Map each outer output port index to its incoming source variable node(s).
    outer_out_sources = Dict{Int, Vector{Any}}(k => Any[] for k in eachindex(out_ports))
    for w in wires(wd)
        src_node = (:port, w.source.box, w.source.port)
        add_node!(src_node)
        tgt_b = w.target.box
        if tgt_b == out_id
            push!(outer_out_sources[w.target.port], src_node)
        else
            tgt_node = box_out_count[tgt_b] == 1 ? (:port, tgt_b, 1) : (:latent, tgt_b)
            add_edge!(src_node, tgt_node)
        end
    end

    return nodes, parents, children, outer_out_sources, box_out_count
end

function _resolve_wd_node(wd::WiringDiagram, spec::Symbol, outer_out_sources, box_out_count)
    in_id = input_id(wd)
    out_ports = output_ports(wd)
    in_ports = input_ports(wd)

    out_matches = findall(==(spec), out_ports)
    if !isempty(out_matches)
        srcs = unique(reduce(vcat, (outer_out_sources[k] for k in out_matches); init = Any[]))
        length(srcs) == 1 && return only(srcs)
        isempty(srcs) &&
            throw(ArgumentError("d_separated: outer output port $(repr(spec)) has no incoming wire"))
        throw(ArgumentError("d_separated: output port name $(repr(spec)) matches multiple distinct variables; pass integer output port indices instead"))
    end

    in_matches = findall(==(spec), in_ports)
    if !isempty(in_matches)
        length(in_matches) == 1 && return (:port, in_id, only(in_matches))
        throw(ArgumentError("d_separated: input port name $(repr(spec)) occurs multiple times"))
    end

    bids = collect(box_ids(wd))
    box_matches = [b for b in bids if box(wd, b).value == spec]
    if !isempty(box_matches)
        length(box_matches) == 1 ||
            throw(ArgumentError("d_separated: box name $(repr(spec)) occurs multiple times"))
        b = only(box_matches)
        return box_out_count[b] == 1 ? (:port, b, 1) : (:latent, b)
    end

    return throw(ArgumentError("d_separated: unknown port or box $(repr(spec)) in wiring diagram"))
end

function _resolve_wd_node(
        wd::WiringDiagram, spec::Integer, outer_out_sources,
        box_out_count
    )
    out_ports = output_ports(wd)
    if !isempty(out_ports)
        1 <= spec <= length(out_ports) ||
            throw(ArgumentError("d_separated: output port index $spec out of range 1:$(length(out_ports))"))
        srcs = unique(outer_out_sources[Int(spec)])
        length(srcs) == 1 && return only(srcs)
        throw(ArgumentError("d_separated: output port $spec has $(length(srcs)) source wires; expected 1"))
    end
    b = Int(spec)
    haskey(box_out_count, b) ||
        throw(ArgumentError("d_separated: unknown box id $b"))
    return box_out_count[b] == 1 ? (:port, b, 1) : (:latent, b)
end

function _resolve_wd_node(::WiringDiagram, spec, _, _)
    return throw(ArgumentError("d_separated: wiring-diagram node selector must be a Symbol or Integer, got $(typeof(spec))"))
end

function d_separated(wd::WiringDiagram, X, Y, Z = Symbol[])
    nodes, parents, children, outer_out_sources, box_out_count = _wiring_diagram_dag(wd)
    resolve(s) = _resolve_wd_node(wd, s, outer_out_sources, box_out_count)
    X_set = Set{Any}(resolve(s) for s in _as_node_list(X))
    Y_set = Set{Any}(resolve(s) for s in _as_node_list(Y))
    Z_set = Set{Any}(resolve(s) for s in _as_node_list(Z))
    return _d_separated_dag(nodes, parents, children, X_set, Y_set, Z_set)
end
