module MarkovCategoriesBayesianNetworkLearningExt

using MarkovCategories
using MarkovCategories: FiniteAxis, FiniteSpace, FiniteKernel, cpt, state
import BayesianNetworkLearning as BNL

function _dcpt_to_fk(dcpt::BNL.DiscreteCPT; exact::Bool=false, atol::Real=1e-10)
    parent_axes = [FiniteAxis(p, copy(st))
                   for (p, st) in zip(dcpt.parents, dcpt.parent_states)]
    child_axis = FiniteAxis(dcpt.node, copy(dcpt.states))
    if exact && dcpt.exact_counts !== nothing
        # Build exact Rational{Int} conditional probability table from exact_counts
        cnt = dcpt.exact_counts
        dims = size(cnt)
        k_states = dims[end]
        p_dims = dims[1:(end - 1)]
        tbl = Array{Rational{Int}}(undef, dims...)
        if isempty(p_dims)
            tot = sum(cnt)
            tot > 0 ||
                throw(ArgumentError("exact_counts sum to zero for root node $(dcpt.node)"))
            for c in 1:k_states
                tbl[c] = cnt[c] // tot
            end
        else
            for ci in CartesianIndices(p_dims)
                tot = sum(cnt[ci, c] for c in 1:k_states)
                tot > 0 ||
                    throw(ArgumentError("exact_counts sum to zero for $(dcpt.node) at parent config $(Tuple(ci))"))
                for c in 1:k_states
                    tbl[ci, c] = cnt[ci, c] // tot
                end
            end
        end
        return cpt(parent_axes, child_axis, tbl; atol=0)
    end
    return cpt(parent_axes, child_axis, dcpt.probs; atol=atol)
end

function _fit_joint_kernel(fit::BNL.DiscreteBNFit; exact::Bool=false, atol::Real=1e-10)
    order = BNL.topological_order(fit.dag)
    axes = [FiniteAxis(v, copy(fit.cpts[v].states)) for v in order]
    idx_of = Dict(v => i for (i, v) in enumerate(order))
    dims = Tuple(length(a.labels) for a in axes)
    cpts_fk = Dict(v => _dcpt_to_fk(fit.cpts[v]; exact=exact, atol=atol) for v in order)
    T = exact && all(eltype(k) <: Rational for k in values(cpts_fk)) ? Rational{Int} :
        Float64
    joint_tbl = Array{T}(undef, dims...)
    for ci in CartesianIndices(dims)
        val = one(T)
        for v in order
            dcpt = fit.cpts[v]
            c_idx = ci[idx_of[v]]
            k = cpts_fk[v]
            if isempty(dcpt.parents)
                val *= k.table[c_idx]
            else
                p_idxs = Tuple(ci[idx_of[p]] for p in dcpt.parents)
                val *= k.table[c_idx, p_idxs...]
            end
        end
        joint_tbl[ci] = val
    end
    return FiniteKernel(FiniteSpace(), FiniteSpace(axes), joint_tbl; atol=exact ? 0 : atol)
end

function MarkovCategories.d_separated(g::BNL.BNGraph, X, Y, Z=Symbol[])
    edges = [(u, v) for (u, v) in BNL.edges_list(g)]
    return MarkovCategories.d_separated(edges, X, Y, Z)
end

function MarkovCategories.is_deterministic(dcpt::BNL.DiscreteCPT;
                                           exact::Bool=false, atol::Real=1e-12)
    k = _dcpt_to_fk(dcpt; exact=exact, atol=exact ? 0 : max(atol, 1e-10))
    return MarkovCategories.is_deterministic(k; atol=exact ? 0 : atol)
end

function MarkovCategories.disintegrate(fit::BNL.DiscreteBNFit, given_vars;
                                       exact::Bool=false, atol::Real=1e-10)
    joint = _fit_joint_kernel(fit; exact=exact, atol=atol)
    return MarkovCategories.disintegrate(joint, given_vars; atol=exact ? 0 : atol)
end

function MarkovCategories.is_conditionally_independent(fit::BNL.DiscreteBNFit,
                                                       X_vars, Y_vars, Z_vars=Symbol[];
                                                       exact::Bool=false, atol::Real=1e-10)
    joint = _fit_joint_kernel(fit; exact=exact, atol=atol)
    return MarkovCategories.is_conditionally_independent(joint, X_vars, Y_vars, Z_vars;
                                                         atol=exact ? 0 : atol)
end

end # module MarkovCategoriesBayesianNetworkLearningExt
