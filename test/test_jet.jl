using JET
using MarkovCategories
using Test

@testset "JET static analysis" begin
    JET.test_package(
        MarkovCategories;
        target_modules = (MarkovCategories,),
        toplevel_logger = nothing,
    )
end
