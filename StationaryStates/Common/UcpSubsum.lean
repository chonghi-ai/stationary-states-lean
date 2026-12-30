import StationaryStates.Common.UcpDisjoint
import StationaryStates.Common.UcpTrotter

/-! Transport the contractivity of every subsum to a common invariant
matrix algebra. The generators need not commute. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] {α : Type} [Fintype α] [DecidableEq α] {J : Type}
    (j : Obs α →⋆ₐ[ℂ] E) (hj : ∀ A, ‖j A‖ = ‖A‖)
    (F : J → E →L[ℂ] E) (L : J → Obs α →ₗ[ℂ] Obs α)
    (he : ∀ i A, F i (j A) = j (L i A)) (hg : ∀ i, AmbientUCPGenerator (F i))

include he in
theorem ambient_intertwine_sum (s : Finset J) (t : ℝ) (A : Obs α) :
    ambientExp (∑ i ∈ s, F i) t (j A) = j (opExp t (∑ i ∈ s, L i) A) := by
  refine ambientExp_intertwine _ j _ ?_ A t
  intro B
  rw [ContinuousLinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => he i _

include hj he hg in
theorem restriction_sum_contract (s : Finset J) {t : ℝ} (ht : 0 ≤ t) (A : Obs α) :
    ‖opExp t (∑ i ∈ s, L i) A‖ ≤ ‖A‖ := by
  rw [← hj _, ← ambient_intertwine_sum j F L he, ← hj A]
  exact ambient_subsum_contract s F (fun i _ => hg i) ht _

end StationaryStates.Common
