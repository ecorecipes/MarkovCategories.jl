# GATlab theories of copy-discard and Markov categories, and the free Markov category.

# ThCopyDiscardCategory
#
# Alias for Catlab's `ThMonoidalCategoryWithDiagonals`: a symmetric monoidal
# category in which every object carries a commutative comonoid
# (`mcopy`/`Δ`, `delete`/`◊`) coherent with the tensor product. Its axioms are
# exactly those of a copy-discard category (Cho and Jacobs 2019; Fritz 2020 --
# see the docstring of `ThMarkovCategory` below for the citations).
# Catlab already ships the theory under the "monoidal category with diagonals"
# name, so this package reuses it rather than redeclaring `mcopy` and `delete`.
# (A docstring cannot be attached to the alias: Julia resolves documentation of
# a module through the module's own binding, so `?ThCopyDiscardCategory` shows
# Catlab's docstring. The alias is documented here and in `ThMarkovCategory`.)
const ThCopyDiscardCategory = ThMonoidalCategoryWithDiagonals

"""
    AbstractCopyDiscardOb

Abstract supertype for objects of a copy-discard category (`ThCopyDiscardCategory`)
other than `FiniteSpace`, such as `RewardSpace` in `CategoricalInfluenceDiagrams.jl`.
Subtyping this wrapper avoids dispatch collisions on `id`, `mcopy`, `delete`, `braid`
and `munit` with the **FinStoch** `@instance ThMarkovCategory{FiniteSpace, FiniteKernel}`.
"""
abstract type AbstractCopyDiscardOb end

"""
    AbstractCopyDiscardHom

Abstract supertype for morphisms of a copy-discard category (`ThCopyDiscardCategory`)
that need not satisfy naturality of discard (for example `RewardKernel` in
`CategoricalInfluenceDiagrams.jl`). Instances implementing `dom`, `codom`, `id`,
`compose`, `otimes`, `munit`, `braid`, `mcopy` and `delete` can be verified with
[`copy_discard_laws`](@ref).
"""
abstract type AbstractCopyDiscardHom end

function _cd_approx(a, b; atol::Real)
    return isapprox(a, b; atol)
end

"""
    copy_discard_laws(X, Y; atol=1e-10) -> NamedTuple
    copy_discard_laws(f, g, h; atol=1e-10, check_markov=false) -> NamedTuple
    copy_discard_laws(f, g, h, f2, g2; atol=1e-10, check_markov=false) -> NamedTuple

Verify the axioms of `ThCopyDiscardCategory` (symmetric monoidal category with a
coherent commutative comonoid `mcopy`/`delete` on every object) on any registered
`@instance` of `ThCopyDiscardCategory` or `ThMarkovCategory`.

- The two-argument form checks object-level laws (`braid_involution`, `coassociativity`,
  `left_counit`, `right_counit`, `cocommutativity`, `copy_coherence`, `delete_coherence`)
  on objects `X` and `Y`.
- The three-argument form takes composable morphisms `f : X → Y`, `g : Y → Z`,
  `h : Z → W` and checks every category, symmetric monoidal, comonoid and coherence
  law (using `f2 = g`, `g2 = h` for braiding naturality and interchange).
- The five-argument form accepts explicit parallel morphisms `f2 : Z2 → W2` and
  `g2 : W2 → U2` (`codom(f2) == dom(g2)`) for the interchange and braiding-naturality
  checks.

When `check_markov=true`, also checks `discard_naturality` (`compose(f, delete(Y)) ≈ delete(X)`),
which holds in `ThMarkovCategory` and generally fails in non-causal copy-discard
categories such as reward kernels. Returns a `NamedTuple` of booleans per law together
with `all_passed`.
"""
function copy_discard_laws(X, Y; atol::Real = 1.0e-10)
    braid_involution = _cd_approx(compose(braid(X, Y), braid(Y, X)), id(otimes(X, Y)); atol)
    coassociativity = _cd_approx(
        compose(mcopy(X), otimes(mcopy(X), id(X))),
        compose(mcopy(X), otimes(id(X), mcopy(X))); atol
    )
    left_counit = _cd_approx(compose(mcopy(X), otimes(delete(X), id(X))), id(X); atol)
    right_counit = _cd_approx(compose(mcopy(X), otimes(id(X), delete(X))), id(X); atol)
    cocommutativity = _cd_approx(compose(mcopy(X), braid(X, X)), mcopy(X); atol)
    copy_coherence = _cd_approx(
        mcopy(otimes(X, Y)),
        compose(
            otimes(mcopy(X), mcopy(Y)),
            otimes(id(X), braid(X, Y), id(Y))
        ); atol
    )
    delete_coherence = _cd_approx(delete(otimes(X, Y)), otimes(delete(X), delete(Y)); atol)
    all_passed = braid_involution && coassociativity && left_counit && right_counit &&
        cocommutativity && copy_coherence && delete_coherence
    return (;
        braid_involution, coassociativity, left_counit, right_counit,
        cocommutativity, copy_coherence, delete_coherence, all_passed,
    )
end

function copy_discard_laws(f, g, h, f2, g2; atol::Real = 1.0e-10, check_markov::Bool = false)
    X, Y = dom(f), codom(f)
    I_ob = munit(typeof(X))
    obj = copy_discard_laws(X, Y; atol)
    associativity = _cd_approx(compose(compose(f, g), h), compose(f, compose(g, h)); atol)
    left_unit = _cd_approx(compose(id(X), f), f; atol)
    right_unit = _cd_approx(compose(f, id(Y)), f; atol)
    monoidal_unit = _cd_approx(otimes(f, id(I_ob)), f; atol) &&
        _cd_approx(otimes(id(I_ob), f), f; atol)
    monoidal_associativity = _cd_approx(
        otimes(otimes(f, g), h), otimes(f, otimes(g, h));
        atol
    )
    braid_naturality = _cd_approx(
        compose(otimes(f, f2), braid(Y, codom(f2))),
        compose(braid(X, dom(f2)), otimes(f2, f)); atol
    )
    interchange = _cd_approx(
        compose(otimes(f, f2), otimes(g, g2)),
        otimes(compose(f, g), compose(f2, g2)); atol
    )
    base_passed = obj.all_passed && associativity && left_unit && right_unit &&
        monoidal_unit && monoidal_associativity && braid_naturality && interchange
    if check_markov
        discard_naturality = _cd_approx(compose(f, delete(Y)), delete(X); atol)
        all_passed = base_passed && discard_naturality
        return (;
            associativity, left_unit, right_unit, monoidal_unit,
            monoidal_associativity, obj.braid_involution, braid_naturality, interchange,
            obj.coassociativity, obj.left_counit, obj.right_counit, obj.cocommutativity,
            obj.copy_coherence, obj.delete_coherence, discard_naturality, all_passed,
        )
    end
    return (;
        associativity, left_unit, right_unit, monoidal_unit, monoidal_associativity,
        obj.braid_involution, braid_naturality, interchange, obj.coassociativity,
        obj.left_counit, obj.right_counit, obj.cocommutativity, obj.copy_coherence,
        obj.delete_coherence, all_passed = base_passed,
    )
end

function copy_discard_laws(f, g, h; atol::Real = 1.0e-10, check_markov::Bool = false)
    return copy_discard_laws(f, g, h, g, h; atol, check_markov)
end

@theory ThMarkovCategory <: ThMonoidalCategoryWithDiagonals begin
    # Naturality of discard: every morphism preserves normalisation.
    f ⋅ ◊(B) == ◊(A) ⊣ [A::Ob, B::Ob, f::(A → B)]
end

# GATlab's `@theory` exports inherited named axioms (`assoc`, `idl`, `idr`) from
# `ThCategory` without defining bindings for them in the generated module. Bind
# each exported axiom to its `AlgAxiom` from `Meta.theory` so every exported
# name in `ThMarkovCategory` is defined.
for scope in ThMarkovCategory.Meta.theory.segments.scopes, binding in scope
    val = GATlab.getvalue(binding)
    if val isa GATlab.AlgAxiom
        ax = nameof(binding)
        if ax isa Symbol && ax in names(ThMarkovCategory) && !isdefined(ThMarkovCategory, ax)
            @eval ThMarkovCategory const $ax = $val
        end
    end
end

@doc """
    ThMarkovCategory

Theory of Markov categories: `ThCopyDiscardCategory` (this package's alias for
Catlab's `ThMonoidalCategoryWithDiagonals`, a symmetric monoidal category with a
coherent commutative comonoid `mcopy`/`delete` on every object, that is, a
copy-discard category) plus the single axiom that discarding is natural, `f ⋅ ◊(B) == ◊(A)` for every `f : A → B`
(every morphism is "causal"). These are the axioms of a Markov category in the
sense of [Fritz2020](@cite), whose copy-discard fragment is the "CD category" of
[ChoJacobs2019](@cite). Copying is deliberately **not** natural: in
**FinStoch**, `f ⋅ Δ(B) ≠ Δ(A) ⋅ (f ⊗ f)` unless `f` is deterministic. This is
the difference between a Markov category and a cartesian one
(`ThCartesianCategory`, where both naturality axioms hold): a symmetric monoidal
category in which every object carries a natural comonoid is cartesian, which is
Fox's theorem [Fox1976](@cite).

The same axioms are given for Mathlib's `CategoryTheory.CopyDiscardCategory` and
`CategoryTheory.MarkovCategory` [Mathlib2020](@cite), which the sibling Lean
developments in `FiniteKernels.jl/proofs/` and `CategoricalBayesianNetworks.jl/proofs/`
use; the `@theory` below and the Lean classes are two statements of the same
axioms, checked to agree by hand rather than mechanically.

The finite stochastic model is registered with
`@instance ThMarkovCategory{FiniteSpace, FiniteKernel}`; the free model is
[`FreeMarkovCategory`](@ref). The complete generated list of operations and
axioms is available as `ThMarkovCategory.Meta.theory`.
""" ThMarkovCategory

@symbolic_model FreeMarkovCategory{ObExpr, HomExpr} ThMarkovCategory begin
    otimes(A::Ob, B::Ob) = associate_unit(new(A, B), munit)
    otimes(f::Hom, g::Hom) = associate(new(f, g))
    compose(f::Hom, g::Hom) = associate_unit(new(f, g; strict = true), id)
end

# Disambiguate `@symbolic_model`-generated `Hom(value, dom::FreeMarkovCategory.Ob, codom::FreeMarkovCategory.Ob)`
# against GATlab/Catlab model-wrapper `Hom(x::Wrapper, args...)` methods.
@noinline function Hom(
        ::GATlab.Syntax.TheoryInterface.WithModel{GATlab.Syntax.TheoryInterface.Dispatch},
        dom::FreeMarkovCategory.Ob,
        codom::FreeMarkovCategory.Ob,
    )
    return throw(MethodError(Hom, (dom, codom)))
end
for _T in (
        GATlab.Stdlib.StdModels.CatWrapper,
        Category,
        ConcreteCategory,
        FinCat,
        CatWithInitial,
        CatWithTerminal,
        CatWithProducts,
        CatWithCoproducts,
        CatWithEqualizers,
        CatWithCoequalizers,
        CatWithPullbacks,
        CatWithPushouts,
    )
    @eval function Hom(x::$_T, dom::FreeMarkovCategory.Ob, codom::FreeMarkovCategory.Ob)
        return Hom(GATlab.Syntax.TheoryInterface.WithModel(x.val), dom, codom)
    end
end

@doc """
    FreeMarkovCategory

Symbolic (free) model of `ThMarkovCategory`, mirroring Catlab's
`FreeSymmetricMonoidalCategory`: objects are built with
`Ob(FreeMarkovCategory, :X)` and generating morphisms with `Hom(:f, X, Y)`;
`compose`, `otimes`, `id`, `braid`, `mcopy` and `delete` build expressions,
with composition and object tensor normalised to be strictly associative and
unital, and morphism tensor normalised to be strictly associative.
Evaluate an expression in **FinStoch** with [`evaluate`](@ref).

```jldoctest
julia> X, Y = Ob(FreeMarkovCategory, :X, :Y); f = Hom(:f, X, Y);

julia> expr = compose(mcopy(X), otimes(f, delete(X)));

julia> dom(expr) == X && codom(expr) == Y
true
```
""" FreeMarkovCategory
