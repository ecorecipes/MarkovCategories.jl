using Test
using MarkovCategories
using Random

@testset "MarkovCategories" begin
    include("test_theory.jl")
    include("test_conditionals.jl")
    include("test_errors.jl")
    include("test_docstrings.jl")
    include("test_aqua.jl")
    include("test_jet.jl")
end
