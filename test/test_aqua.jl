using Aqua
using MarkovCategories
using Test

@testset "Aqua package quality" begin
    # `FiniteSpace` and `FiniteKernel` live in sibling `FiniteKernels.jl`, which is
    # deliberately Catlab-free (ADR 0001); `MarkovCategories.jl` is the single place
    # that binds Catlab's `ThMarkovCategory` operations to them.
    Aqua.test_all(
        MarkovCategories;
        piracies = (treat_as_own = [FiniteSpace, FiniteKernel],),
    )
end
