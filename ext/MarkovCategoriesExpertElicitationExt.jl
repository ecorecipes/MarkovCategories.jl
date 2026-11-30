module MarkovCategoriesExpertElicitationExt

using MarkovCategories
using MarkovCategories: FiniteAxis, FiniteSpace, FiniteKernel, cpt, state,
                        compose_kernel, tensor_kernel, copy_kernel, identity_kernel
import ExpertElicitation as EE

function _ecpt_to_fk(ecpt::EE.ElicitedCPT; atol::Real=1e-10)
    parent_axes = [FiniteAxis(n, copy(s))
                   for (n, s) in zip(ecpt.parent_names, ecpt.parent_states)]
    child_axis = FiniteAxis(ecpt.child_name, copy(ecpt.child_states))
    return cpt(parent_axes, child_axis, ecpt.table; atol=atol)
end

function MarkovCategories.is_deterministic(ecpt::EE.ElicitedCPT; atol::Real=1e-12)
    return MarkovCategories.is_deterministic(_ecpt_to_fk(ecpt; atol=max(atol, 1e-10));
                                             atol=atol)
end

function MarkovCategories.disintegrate(root_prior::AbstractVector{<:Real},
                                       ecpt::EE.ElicitedCPT;
                                       atol::Real=1e-10)
    length(ecpt.parent_names) == 1 ||
        throw(ArgumentError("disintegrate(prior, ecpt) requires a single-parent ElicitedCPT"))
    k = _ecpt_to_fk(ecpt; atol=atol)
    p_axis = FiniteAxis(ecpt.parent_names[1], copy(ecpt.parent_states[1]))
    p_k = state(FiniteSpace(p_axis), collect(root_prior); atol=atol)
    joint = compose_kernel(compose_kernel(p_k,
                                          copy_kernel(eltype(p_k), FiniteSpace(p_axis))),
                           tensor_kernel(identity_kernel(eltype(p_k), FiniteSpace(p_axis)),
                                         k))
    return MarkovCategories.disintegrate(joint, ecpt.child_name; atol=atol)
end

end # module MarkovCategoriesExpertElicitationExt
