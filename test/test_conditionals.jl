using Catlab: @instance
using Catlab.WiringDiagrams: WiringDiagram, to_wiring_diagram, add_box!, add_wire!, Box,
                             input_id, output_id

module _MiniRewardCD
using Catlab: @instance
using MarkovCategories
import MarkovCategories: dom, codom, id, compose, otimes, munit, braid, mcopy, delete

struct MiniRewardOb <: AbstractCopyDiscardOb
    space::FiniteSpace
end
Base.:(==)(a::MiniRewardOb, b::MiniRewardOb) = a.space == b.space

struct MiniRewardHom <: AbstractCopyDiscardHom
    kernel::FiniteKernel
    reward::Array{Float64}
end
function Base.isapprox(a::MiniRewardHom, b::MiniRewardHom; kwargs...)
    return isapprox(a.kernel, b.kernel; kwargs...) &&
           size(a.reward) == size(b.reward) &&
           isapprox(a.reward, b.reward; kwargs...)
end

_rk(r::MiniRewardHom) = FiniteKernel(r.kernel.dom, r.kernel.codom, r.reward; check=false)

@instance ThCopyDiscardCategory{MiniRewardOb,MiniRewardHom} begin
    dom(r::MiniRewardHom) = MiniRewardOb(r.kernel.dom)
    codom(r::MiniRewardHom) = MiniRewardOb(r.kernel.codom)
    id(X::MiniRewardOb) = MiniRewardHom(identity_kernel(X.space),
                                        zeros(Float64,
                                              size(identity_kernel(X.space).table)))
    function compose(a::MiniRewardHom, b::MiniRewardHom)
        K = compose_kernel(a.kernel, b.kernel)
        W = compose_kernel(_rk(a), b.kernel).table .+
            compose_kernel(a.kernel, _rk(b)).table
        return MiniRewardHom(K, W)
    end
    otimes(X::MiniRewardOb, Y::MiniRewardOb) = MiniRewardOb(tensor_space(X.space, Y.space))
    function otimes(a::MiniRewardHom, b::MiniRewardHom)
        K = tensor_kernel(a.kernel, b.kernel)
        W = tensor_kernel(_rk(a), b.kernel).table .+
            tensor_kernel(a.kernel, _rk(b)).table
        return MiniRewardHom(K, W)
    end
    munit(::Type{MiniRewardOb}) = MiniRewardOb(FiniteSpace())
    function braid(X::MiniRewardOb, Y::MiniRewardOb)
        K = swap_kernel(X.space, Y.space)
        return MiniRewardHom(K, zeros(Float64, size(K.table)))
    end
    function mcopy(X::MiniRewardOb)
        K = copy_kernel(X.space)
        return MiniRewardHom(K, zeros(Float64, size(K.table)))
    end
    function delete(X::MiniRewardOb)
        K = discard_kernel(X.space)
        return MiniRewardHom(K, zeros(Float64, size(K.table)))
    end
end
function otimes(a::MiniRewardHom, b::MiniRewardHom, cs::MiniRewardHom...)
    return foldl(otimes, (b, cs...); init=a)
end
end # module

@testset "conditionals, determinism and d-separation" begin
    @testset "synthetic determinism" begin
        rng = Random.Xoshiro(11)
        SX = FiniteSpace(:X, [:x0, :x1])
        SY = FiniteSpace(:Y, [:y0, :y1, :y2])
        SZ = FiniteSpace(:Z, [:z0, :z1])

        det_f = deterministic(SX, SY, x -> x == :x0 ? :y0 : :y2)
        det_g = deterministic(SY, SZ, y -> y == :y1 ? :z0 : :z1)
        stoch_f = random_kernel(rng, SX, SY)

        @test is_deterministic(det_f)
        @test is_deterministic(det_g)
        @test is_deterministic(compose(det_f, det_g))
        @test is_deterministic(otimes(det_f, det_g))
        @test is_deterministic(id(SX))
        @test is_deterministic(mcopy(SX))
        @test is_deterministic(delete(SX))
        @test is_deterministic(braid(SX, SY))
        @test is_deterministic(point_mass(SX, :x1))
        @test !is_deterministic(stoch_f)
        @test !is_deterministic(uniform(SX))

        # Exact Rational deterministic kernel with atol = 0
        det_rat = FiniteKernel(SX, SZ, Rational{Int}[1//1 0//1; 0//1 1//1])
        stoch_rat = FiniteKernel(SX, SZ, Rational{Int}[1//2 0//1; 1//2 1//1])
        @test is_deterministic(det_rat; atol=0)
        @test !is_deterministic(stoch_rat; atol=0)

        # Unnormalized / zero-column kernel built with check=false is NOT deterministic
        zero_col = FiniteKernel(SX, SZ, [1.0 0.0; 0.0 0.0]; check=false)
        @test !is_deterministic(zero_col)

        # Symbolic FreeMarkovCategory.Hom expressions
        X, Y, Z = Ob(FreeMarkovCategory, :X, :Y, :Z)
        f = Hom(:f, X, Y)
        g = Hom(:g, Y, Z)
        expr_chain = compose(f, g)
        expr_fanout = compose(mcopy(X), otimes(f, compose(f, g)))

        env_det = Dict(:X => SX, :Y => SY, :Z => SZ, :f => det_f, :g => det_g)
        env_stoch = Dict(:X => SX, :Y => SY, :Z => SZ, :f => stoch_f, :g => det_g)
        @test is_deterministic(expr_chain, env_det)
        @test is_deterministic(expr_fanout, env_det)
        @test !is_deterministic(expr_chain, env_stoch)
        @test !is_deterministic(expr_fanout, env_stoch)
        @test is_deterministic(compose(f, delete(Y)), env_stoch)

        # Agreement with direct evaluation of the symbolic copy-commutation axiom
        for (expr, env) in ((expr_chain, env_det), (expr_chain, env_stoch),
                            (expr_fanout, env_det), (expr_fanout, env_stoch))
            lhs = evaluate(compose(expr, mcopy(codom(expr))), env)
            rhs = evaluate(compose(mcopy(dom(expr)), otimes(expr, expr)), env)
            @test is_deterministic(expr, env) == isapprox(lhs, rhs; atol=1e-12)
        end
    end

    @testset "exact disintegration and conditionals" begin
        rng = Random.Xoshiro(23)
        SX = FiniteSpace(:X, [:x0, :x1])
        SY = FiniteSpace(:Y, [:y0, :y1, :y2])
        SZ = FiniteSpace(:Z, [:z0, :z1])
        SA = FiniteSpace(:A, [:a0, :a1])

        # 1. Exact Rational joint state I → X ⊗ Y
        joint_rat = FiniteKernel(FiniteSpace(), SX ⊗ SY,
                                 Rational{Int}[1//6 1//12 1//4;
                                               1//6 1//6 1//6])
        res = disintegrate(joint_rat, :X; atol=0)
        @test res.verified
        @test eltype(res.marginal) === Rational{Int}
        @test eltype(res.conditional) === Rational{Int}
        @test dom(res.marginal) == FiniteSpace() && codom(res.marginal) == SX
        @test dom(res.conditional) == SX && codom(res.conditional) == SY
        @test res.marginal.table == Rational{Int}[1 // 2, 1 // 2]
        @test probability(res.conditional, :y0, :x0) == 1 // 3
        @test probability(res.conditional, :y1, :x0) == 1 // 6
        @test probability(res.conditional, :y2, :x0) == 1 // 2
        @test conditional_kernel(joint_rat, :X; atol=0) == res.conditional
        # Exact categorical disintegration equation: p_X ⋅ Δ_X ⋅ (id_X ⊗ k) == joint
        recon = compose(res.marginal, copy_kernel(Rational{Int}, SX),
                        otimes(identity_kernel(Rational{Int}, SX), res.conditional))
        @test recon == joint_rat

        # Conditioning on non-first axis (:Y)
        res_y = disintegrate(joint_rat, :Y; atol=0)
        @test res_y.verified
        @test dom(res_y.conditional) == SY && codom(res_y.conditional) == SX
        @test probability(res_y.conditional, :x0, :y0) == 1 // 2
        @test probability(res_y.conditional, :x1, :y1) == 2 // 3

        # 2. Zero-measure columns: uniform fallback preserves stochasticity and exact Rationals
        zero_joint = FiniteKernel(FiniteSpace(), SX ⊗ SY,
                                  Rational{Int}[1//3 2//3 0//1;
                                                0//1 0//1 0//1])
        res_z = disintegrate(zero_joint, :X; atol=0)
        @test res_z.verified
        @test is_stochastic(res_z.conditional; atol=0)
        @test eltype(res_z.conditional) === Rational{Int}
        # On zero-measure :x1, conditional falls back to uniform 1//3 over SY
        for y in (:y0, :y1, :y2)
            @test probability(res_z.conditional, y, :x1) == 1 // 3
        end
        # Disintegration still reconstructs the zero-measure row exactly
        recon_z = compose(res_z.marginal, copy_kernel(Rational{Int}, SX),
                          otimes(identity_kernel(Rational{Int}, SX), res_z.conditional))
        @test recon_z == zero_joint

        # 3. General parametrised kernel f : A → X ⊗ Y (non-unit domain!)
        f_gen = random_kernel(rng, SA, SX ⊗ SY)
        dis_gen = disintegrate(f_gen, [1])
        @test dis_gen.verified
        @test dom(dis_gen.marginal) == SA && codom(dis_gen.marginal) == SX
        @test dom(dis_gen.conditional) == SA ⊗ SX && codom(dis_gen.conditional) == SY
        # Check full categorical disintegration equation directly
        recon_gen = compose(mcopy(SA),
                            otimes(id(SA), dis_gen.marginal),
                            otimes(id(SA), mcopy(SX)),
                            otimes(braid(SA, SX), id(SX)),
                            otimes(id(SX), dis_gen.conditional))
        @test recon_gen ≈ f_gen

        # 4. 3-way joint with multiple / reversed given axes, empty axes, all axes
        p3 = random_kernel(rng, FiniteSpace(), SX ⊗ SY ⊗ SZ)
        dis_zx = disintegrate(p3, [:Z, :X])
        @test dis_zx.verified
        @test dom(dis_zx.conditional) == SZ ⊗ SX && codom(dis_zx.conditional) == SY
        dis_empty = disintegrate(p3, Symbol[])
        @test dis_empty.verified
        @test dom(dis_empty.conditional) == FiniteSpace() &&
              codom(dis_empty.conditional) == SX ⊗ SY ⊗ SZ
        @test dis_empty.conditional ≈ p3
        dis_all = disintegrate(p3, [1, 2, 3])
        @test dis_all.verified
        @test codom(dis_all.conditional) == FiniteSpace()

        # Errors on invalid axis specifications
        @test_throws ArgumentError disintegrate(p3, 4)
        @test_throws ArgumentError disintegrate(p3, :Missing)
        @test_throws ArgumentError disintegrate(p3, [1, 1])
        dup_space = SX ⊗ SX
        p_dup = random_kernel(rng, FiniteSpace(), dup_space)
        @test_throws ArgumentError disintegrate(p_dup, :X)
        @test disintegrate(p_dup, 1).verified
    end

    @testset "conditional independence and d-separation (Markov motifs)" begin
        rng = Random.Xoshiro(37)
        SX = FiniteSpace(:X, [:x0, :x1])
        SY = FiniteSpace(:Y, [:y0, :y1])
        SZ = FiniteSpace(:Z, [:z0, :z1])
        SW = FiniteSpace(:W, [:w0, :w1])

        X, Y, Z, W = Ob(FreeMarkovCategory, :X, :Y, :Z, :W)
        I = munit(FreeMarkovCategory.Ob)

        # Strongly informative non-degenerate kernels so statistical dependencies are visible
        pX = state(SX, [0.4, 0.6])
        pY = state(SY, [0.3, 0.7])
        pZ = state(SZ, [0.45, 0.55])
        k_xz = cpt([factors(SX)[1]], factors(SZ)[1], [0.9 0.1; 0.15 0.85])
        k_zy = cpt([factors(SZ)[1]], factors(SY)[1], [0.85 0.15; 0.1 0.9])
        k_zx = cpt([factors(SZ)[1]], factors(SX)[1], [0.9 0.1; 0.2 0.8])
        # Collider Z = noisy XOR of X and Y
        k_xy_z = cpt([factors(SX)[1], factors(SY)[1]], factors(SZ)[1],
                     reshape([0.95, 0.1, 0.1, 0.95, 0.05, 0.9, 0.9, 0.05], 2, 2, 2))
        k_zw = cpt([factors(SZ)[1]], factors(SW)[1], [0.9 0.1; 0.1 0.9])

        # 1. Chain: X → Z → Y
        h_pX = Hom(:pX, I, X)
        h_xz = Hom(:k_xz, X, Z)
        h_zy = Hom(:k_zy, Z, Y)
        chain_expr = compose(h_pX, mcopy(X),
                             otimes(id(X), compose(h_xz, mcopy(Z), otimes(id(Z), h_zy))))
        chain_wd = to_wiring_diagram(chain_expr)
        chain_joint = evaluate(chain_expr,
                               Dict(:X => SX, :Y => SY, :Z => SZ, :pX => pX, :k_xz => k_xz,
                                    :k_zy => k_zy))
        @test !d_separated(chain_wd, :X, :Y, Symbol[])
        @test d_separated(chain_wd, :X, :Y, :Z)
        @test !is_conditionally_independent(chain_joint, :X, :Y, Symbol[])
        @test is_conditionally_independent(chain_joint, :X, :Y, :Z)
        # Integer port indexing matches output axis order
        @test d_separated(chain_wd, 1, 3, 2)
        @test is_conditionally_independent(chain_joint, 1, 3, 2)

        # 2. Fork: X ← Z → Y
        h_pZ = Hom(:pZ, I, Z)
        h_zx = Hom(:k_zx, Z, X)
        fork_expr = compose(h_pZ, mcopy(Z),
                            otimes(h_zx, compose(mcopy(Z), otimes(id(Z), h_zy))))
        fork_wd = to_wiring_diagram(fork_expr)
        fork_joint = evaluate(fork_expr,
                              Dict(:X => SX, :Y => SY, :Z => SZ, :pZ => pZ, :k_zx => k_zx,
                                   :k_zy => k_zy))
        @test !d_separated(fork_wd, :X, :Y, Symbol[])
        @test d_separated(fork_wd, :X, :Y, :Z)
        @test !is_conditionally_independent(fork_joint, :X, :Y, Symbol[])
        @test is_conditionally_independent(fork_joint, :X, :Y, :Z)

        # Open fork (Z is an outer input port): X ← Z → Y
        open_fork_wd = to_wiring_diagram(compose(mcopy(Z), otimes(h_zx, h_zy)))
        @test !d_separated(open_fork_wd, :X, :Y, Symbol[])
        @test d_separated(open_fork_wd, :X, :Y, :Z)

        # 3. Collider: X → Z ← Y, plus descendant Z → W
        h_pY = Hom(:pY, I, Y)
        h_col = Hom(:k_col, X ⊗ Y, Z)
        h_zw = Hom(:k_zw, Z, W)
        col_expr = compose(otimes(h_pX, h_pY),
                           otimes(mcopy(X), mcopy(Y)),
                           otimes(id(X), braid(X, Y), id(Y)),
                           otimes(id(X), id(Y),
                                  compose(h_col, mcopy(Z), otimes(id(Z), h_zw))))
        col_wd = to_wiring_diagram(col_expr)
        col_joint = evaluate(col_expr,
                             Dict(:X => SX, :Y => SY, :Z => SZ, :W => SW, :pX => pX,
                                  :pY => pY, :k_col => k_xy_z, :k_zw => k_zw))
        # Unconditioned: X ⊥ Y
        @test d_separated(col_wd, :X, :Y, Symbol[])
        @test is_conditionally_independent(col_joint, :X, :Y, Symbol[])
        # Conditioned on collider Z: X and Y become dependent!
        @test !d_separated(col_wd, :X, :Y, :Z)
        @test !is_conditionally_independent(col_joint, :X, :Y, :Z)
        # Conditioned on descendant W of collider Z: X and Y also become dependent!
        @test !d_separated(col_wd, :X, :Y, :W)
        @test !is_conditionally_independent(col_joint, :X, :Y, :W)
        # W is separated from (X, Y) given Z
        @test d_separated(col_wd, [:X, :Y], :W, :Z)
        @test is_conditionally_independent(col_joint, [:X, :Y], :W, :Z)

        # 4. Randomised soundness check across random FinStoch parameterisations:
        #    graphical d_separated ⟹ numerical is_conditionally_independent
        for trial in 1:5
            env_r = Dict(:X => SX, :Y => SY, :Z => SZ, :W => SW,
                         :pX => random_kernel(rng, FiniteSpace(), SX),
                         :pY => random_kernel(rng, FiniteSpace(), SY),
                         :pZ => random_kernel(rng, FiniteSpace(), SZ),
                         :k_xz => random_kernel(rng, SX, SZ),
                         :k_zx => random_kernel(rng, SZ, SX),
                         :k_zy => random_kernel(rng, SZ, SY),
                         :k_col => random_kernel(rng, SX ⊗ SY, SZ),
                         :k_zw => random_kernel(rng, SZ, SW))
            @test is_conditionally_independent(evaluate(chain_expr, env_r), :X, :Y, :Z)
            @test is_conditionally_independent(evaluate(fork_expr, env_r), :X, :Y, :Z)
            @test is_conditionally_independent(evaluate(col_expr, env_r), :X, :Y, Symbol[])
            @test is_conditionally_independent(evaluate(col_expr, env_r), [:X, :Y], :W, :Z)
        end

        # 5. Multi-output latent box: outputs of a single joint box share randomness
        h_joint = Hom(:j, I, X ⊗ Y)
        wd_joint = to_wiring_diagram(h_joint)
        @test !d_separated(wd_joint, :X, :Y, Symbol[])

        # 6. Parametrised conditional independence on a general kernel A → X ⊗ Y ⊗ Z
        SA = FiniteSpace(:A, [:a0, :a1])
        k_az = random_kernel(rng, SA, SZ)
        k_az_x = random_kernel(rng, SA ⊗ SZ, SX)
        k_az_y = random_kernel(rng, SA ⊗ SZ, SY)
        # Build A → X ⊗ Y ⊗ Z where X ⊥ Y | (A, Z)
        AZ = SA ⊗ SZ
        f_ci = compose(mcopy(SA),
                       otimes(id(SA), k_az),
                       mcopy(AZ),
                       otimes(mcopy(AZ), otimes(delete(SA), id(SZ))),
                       otimes(k_az_x, k_az_y, id(SZ)))
        @test is_conditionally_independent(f_ci, :X, :Y, :Z)

        # Overlap error check
        @test_throws ArgumentError is_conditionally_independent(chain_joint, :X, :X, :Z)
        @test_throws ArgumentError is_conditionally_independent(chain_joint, :X, :Y, :X)
        # Empty X or Y is vacuously independent
        @test is_conditionally_independent(chain_joint, Symbol[], :Y, :Z)

        # Exact Rational conditional independence
        p_indep_rat = state(SX, Rational{Int}[1 // 3, 2 // 3]) ⊗
                      state(SY, Rational{Int}[1 // 4, 3 // 4])
        @test is_conditionally_independent(p_indep_rat, :X, :Y, Symbol[]; atol=0)
    end

    @testset "d_separated on general DAG representations" begin
        # Pair edges: M-structure U1 → X, U1 → Z, U2 → Z, U2 → Y
        m_edges = [:U1 => :X, :U1 => :Z, :U2 => :Z, :U2 => :Y]
        @test d_separated(m_edges, :X, :Y, Symbol[])
        @test !d_separated(m_edges, :X, :Y, :Z)
        @test d_separated(m_edges, :X, :Y, [:Z, :U1])
        @test d_separated(m_edges, :X, :Y, [:Z, :U2])

        # Tuple edges: Diamond X → A → Y, X → B → Y
        diamond = [(:X, :A), (:X, :B), (:A, :Y), (:B, :Y)]
        @test !d_separated(diamond, :X, :Y, Symbol[])
        @test !d_separated(diamond, :X, :Y, :A)
        @test !d_separated(diamond, :X, :Y, :B)
        @test d_separated(diamond, :X, :Y, [:A, :B])
        @test d_separated(diamond, :A, :B, :X)
        @test !d_separated(diamond, :A, :B, [:X, :Y])

        # Adjacency Dict
        adj_dict = Dict(:X => [:Z], :Z => [:Y], :Y => Symbol[])
        @test d_separated(adj_dict, :X, :Y, :Z)
        @test !d_separated(adj_dict, :X, :Y, Symbol[])
        @test_throws ArgumentError d_separated(adj_dict, :X, :Unknown, :Z)

        # Adjacency Matrix (1 → 2 → 3 and 1 → 4 → 3)
        A = [0 1 0 1;
             0 0 1 0;
             0 0 0 0;
             0 0 1 0]
        @test !d_separated(A, 1, 3, Int[])
        @test !d_separated(A, 1, 3, 2)
        @test d_separated(A, 1, 3, [2, 4])
        @test d_separated(A, 2, 4, 1)
        @test !d_separated(A, 2, 4, [1, 3])
        @test_throws ArgumentError d_separated(ones(Int, 2, 3), 1, 2)
        @test_throws ArgumentError d_separated(A, 1, 5)

        # Cycle detection
        @test_throws ArgumentError d_separated([:A => :B, :B => :A], :A, :B)
        @test_throws ArgumentError d_separated([0 1; 1 0], 1, 2)
    end

    @testset "ThCopyDiscardCategory / AbstractCopyDiscardHom hook" begin
        rng = Random.Xoshiro(53)
        SX = FiniteSpace(:X, [:x0, :x1])
        SY = FiniteSpace(:Y, [:y0, :y1, :y2])
        SZ = FiniteSpace(:Z, [:z0, :z1])
        SW = FiniteSpace(:W, [:w0, :w1])

        f = random_kernel(rng, SX, SY)
        g = random_kernel(rng, SY, SZ)
        h = random_kernel(rng, SZ, SW)
        laws_finstoch = copy_discard_laws(f, g, h; check_markov=true)
        @test laws_finstoch.all_passed
        @test laws_finstoch.discard_naturality

        # Test custom copy-discard instance (expectation-semiring reward kernels)
        RX = _MiniRewardCD.MiniRewardOb(SX)
        RY = _MiniRewardCD.MiniRewardOb(SY)
        RZ = _MiniRewardCD.MiniRewardOb(SZ)
        RW = _MiniRewardCD.MiniRewardOb(SW)
        @test RX isa AbstractCopyDiscardOb

        rf = _MiniRewardCD.MiniRewardHom(f, randn(rng, size(f.table)))
        rg = _MiniRewardCD.MiniRewardHom(g, randn(rng, size(g.table)))
        rh = _MiniRewardCD.MiniRewardHom(h, randn(rng, size(h.table)))
        @test rf isa AbstractCopyDiscardHom

        laws_cd = copy_discard_laws(rf, rg, rh)
        @test laws_cd.all_passed
        # Discard is NOT natural when rewards are nonzero!
        laws_cd_markov = copy_discard_laws(rf, rg, rh; check_markov=true)
        @test !laws_cd_markov.discard_naturality
        @test !laws_cd_markov.all_passed

        # Zero-reward morphisms DO satisfy discard naturality
        rf0 = _MiniRewardCD.MiniRewardHom(f, zeros(size(f.table)))
        @test copy_discard_laws(rf0, rg, rh; check_markov=true).discard_naturality
    end

    @testset "no method ambiguities" begin
        # Exclude GATlab's upstream `@symbolic_model`-generated `Hom(value, dom, codom)`
        # constructor against Catlab's `Hom(x::Category, args...)`.
        own_ambs = filter(Test.detect_ambiguities(MarkovCategories)) do (m1, m2)
            return any(m -> m.module === MarkovCategories &&
                           !occursin("SymbolicModels.jl", string(m.file)), (m1, m2))
        end
        @test isempty(own_ambs)
    end
end
