module MarkovCategoriesEcologicalMonitoringExt

using MarkovCategories
using MarkovCategories: FiniteAxis, FiniteSpace, FiniteKernel, state,
                        compose_kernel, tensor_kernel, copy_kernel, identity_kernel
import EcologicalMonitoring as EM

function _to_fk(ch::EM.ObservationChannel{T};
                atol::Real=(T <: Rational || T <: Integer) ? 0 : 1e-12) where {T<:Real}
    dom_sp = FiniteSpace(FiniteAxis(ch.state_name, copy(ch.states)))
    codom_sp = FiniteSpace(FiniteAxis(ch.obs_name, copy(ch.observations)))
    return FiniteKernel(dom_sp, codom_sp, copy(ch.likelihood); atol=atol)
end

function MarkovCategories.is_deterministic(ch::EM.ObservationChannel{T};
                                           atol::Real=(T <: Rational || T <: Integer) ? 0 :
                                                      1e-12) where {T<:Real}
    return MarkovCategories.is_deterministic(_to_fk(ch; atol=atol); atol=atol)
end

function MarkovCategories.disintegrate(prior::AbstractVector{<:Real},
                                       ch::EM.ObservationChannel;
                                       atol::Real=1e-12)
    length(prior) == length(ch.states) ||
        throw(ArgumentError("prior length $(length(prior)) does not match channel state count $(length(ch.states))"))
    exact = (eltype(prior) <: Union{Rational,Integer}) &&
            (eltype(ch.likelihood) <: Union{Rational,Integer})
    tol = exact ? 0 : atol
    obs_name = ch.obs_name === ch.state_name ? Symbol(ch.obs_name, :_obs) : ch.obs_name
    st_axis = FiniteAxis(ch.state_name, copy(ch.states))
    obs_axis = FiniteAxis(obs_name, copy(ch.observations))
    p_k = state(FiniteSpace(st_axis), collect(prior); atol=tol)
    k = FiniteKernel(FiniteSpace(st_axis), FiniteSpace(obs_axis), copy(ch.likelihood);
                     atol=tol)
    joint = compose_kernel(compose_kernel(p_k,
                                          copy_kernel(eltype(p_k), FiniteSpace(st_axis))),
                           tensor_kernel(identity_kernel(eltype(p_k), FiniteSpace(st_axis)),
                                         k))
    return MarkovCategories.disintegrate(joint, obs_name; atol=tol)
end

function MarkovCategories.copy_discard_laws(f::EM.ObservationChannel,
                                            g::EM.ObservationChannel,
                                            h::EM.ObservationChannel;
                                            atol::Real=1e-10,
                                            check_markov::Bool=true)
    return MarkovCategories.copy_discard_laws(_to_fk(f), _to_fk(g), _to_fk(h);
                                              atol=atol, check_markov=check_markov)
end

end # module MarkovCategoriesEcologicalMonitoringExt
