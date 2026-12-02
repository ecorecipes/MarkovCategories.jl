# FinStoch as a model of ThMarkovCategory, and evaluation of free expressions.
# `UnboundGeneratorError`, which `evaluate` throws, is defined in errors.jl.

# FinStoch: finite spaces and stochastic kernels as a model of ThMarkovCategory.
#
# Registers the Catlab generic functions on FiniteSpace and FiniteKernel so
# that compose, otimes (⊗), id, braid (σ), mcopy (Δ), delete (◊), munit and
# dom/codom all work on kernels. (GATlab attaches a docstring placed here to a
# generated symbol, so the model is documented in this comment and in the
# API page instead.)
@instance ThMarkovCategory{FiniteSpace, FiniteKernel} begin
    dom(k::FiniteKernel) = k.dom
    codom(k::FiniteKernel) = k.codom

    id(X::FiniteSpace) = identity_kernel(X)
    compose(k::FiniteKernel, l::FiniteKernel) = compose_kernel(k, l)

    otimes(X::FiniteSpace, Y::FiniteSpace) = tensor_space(X, Y)
    otimes(k::FiniteKernel, l::FiniteKernel) = tensor_kernel(k, l)
    munit(::Type{FiniteSpace}) = FiniteSpace()

    braid(X::FiniteSpace, Y::FiniteSpace) = swap_kernel(X, Y)
    mcopy(X::FiniteSpace) = copy_kernel(X)
    delete(X::FiniteSpace) = discard_kernel(X)
end

# Free expressions are normalised to n-ary `compose(f, g, h)` and
# `otimes(X, Y, Z)`; fold them so that `evaluate` (and users) can pass more
# than two arguments.
function compose(k::FiniteKernel, l::FiniteKernel, ms::FiniteKernel...)
    return compose(compose(k, l), ms...)
end
otimes(k::FiniteKernel, l::FiniteKernel, ms::FiniteKernel...) = otimes(otimes(k, l), ms...)
otimes(X::FiniteSpace, Y::FiniteSpace, Zs::FiniteSpace...) = otimes(otimes(X, Y), Zs...)

function _lookup_generator(generators::AbstractDict{Symbol}, e)
    name = first(e)
    return haskey(generators, name) ? generators[name] : throw(UnboundGeneratorError(name))
end

function _lookup_generator(generators::AbstractDict, e)
    return haskey(generators, e) ? generators[e] : throw(UnboundGeneratorError(first(e)))
end

function _generator_type_hint(generators::AbstractDict{Symbol}, name)
    return " (if an object and a morphism share the name $(repr(name)), key `generators` by generator expressions instead of Symbols)"
end
_generator_type_hint(::AbstractDict, _) = ""

function _evaluate(expr::GATExpr, generators::AbstractDict)
    function lookup_ob(e)
        val = _lookup_generator(generators, e)
        val isa FiniteSpace ||
            throw(
            ArgumentError(
                "object generator $(repr(first(e))) must be bound to a FiniteSpace, got $(typeof(val))" *
                    _generator_type_hint(generators, first(e))
            )
        )
        return val
    end
    function eval_ob(ob_expr)
        return functor(
            (FiniteSpace, FiniteKernel), ob_expr;
            terms = Dict(:Ob => lookup_ob)
        )
    end
    function lookup_hom(e)
        val = _lookup_generator(generators, e)
        val isa FiniteKernel ||
            throw(
            ArgumentError(
                "morphism generator $(repr(first(e))) must be bound to a FiniteKernel, got $(typeof(val))" *
                    _generator_type_hint(generators, first(e))
            )
        )
        expected_dom = eval_ob(dom(e))
        dom(val) == expected_dom ||
            throw(SpaceMismatchError(:evaluate, expected_dom, dom(val)))
        expected_codom = eval_ob(codom(e))
        codom(val) == expected_codom ||
            throw(SpaceMismatchError(:evaluate, expected_codom, codom(val)))
        return val
    end
    return functor(
        (FiniteSpace, FiniteKernel), expr;
        terms = Dict(:Ob => lookup_ob, :Hom => lookup_hom)
    )
end

# Catlab defines `evaluate(f::HomExpr, xs...)` for compiled Julia programs; the
# methods below are more specific than it, and are split by expression type so
# that no ambiguity arises with `AbstractDict{Symbol}`.
"""
    evaluate(expr, generators::AbstractDict) -> FiniteSpace or FiniteKernel

Evaluate a [`FreeMarkovCategory`](@ref) expression in **FinStoch** by the
structure-preserving functor determined by `generators`, which maps each object
generator to a `FiniteSpace` and each morphism generator to a
`FiniteKernel` (both from `FiniteKernels.jl`). Keys may be the generator
expressions themselves or their names (`Symbol`s); if an object generator and a
morphism generator share the same `Symbol`, key `generators` by generator
expressions to avoid a collision. Every `compose`/`otimes`/`mcopy`/... node is
interpreted by the FinStoch instance of `ThMarkovCategory`.

Throws [`UnboundGeneratorError`](@ref) for a generator that is not in the
dictionary, `ArgumentError` if an object generator is not bound to a
`FiniteSpace` or a morphism generator is not bound to a `FiniteKernel`, and
`SpaceMismatchError` if a morphism generator's kernel has domain or codomain
differing from the evaluated domain or codomain of the generator.

```jldoctest
julia> X, Y = Ob(FreeMarkovCategory, :X, :Y); f = Hom(:f, X, Y);

julia> SX = FiniteSpace(:X, [:a, :b]); SY = FiniteSpace(:Y, [:u, :v]);

julia> k = cpt(factors(SX), factors(SY)[1], [0.9 0.1; 0.2 0.8]);

julia> evaluate(compose(f, delete(Y)), Dict(:X => SX, :Y => SY, :f => k)) ≈ delete(SX)
true
```
"""
evaluate(expr::FreeMarkovCategory.Hom, generators::AbstractDict) = _evaluate(expr, generators)
evaluate(expr::FreeMarkovCategory.Hom, generators::AbstractDict{Symbol}) = _evaluate(expr, generators)
evaluate(expr::FreeMarkovCategory.Ob, generators::AbstractDict) = _evaluate(expr, generators)
evaluate(expr::FreeMarkovCategory.Ob, generators::AbstractDict{Symbol}) = _evaluate(expr, generators)
