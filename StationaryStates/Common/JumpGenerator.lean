import StationaryStates.Common.JumpPositivity
import StationaryStates.Common.GKForm

/-! Drift and completely positive part of the concrete time-integral generator. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι)

theorem timeGen_gk : GKForm (timeGen β κ hκ H hH S) := by
  refine ⟨timeGen_one β κ hκ H hH S, ∑ a, jumpAverage β κ hκ H hH (S a), boxK β κ H S,
    isCP_sum _ _ (fun a _ => isCP_jumpAverage β κ hκ H hH (S a)), ?_⟩
  intro A
  rw [LinearMap.sum_apply]
  rfl

/-- A unital completely positive update gives a generator with drift I/2. -/
theorem gkForm_update {E : Obs ι →ₗ[ℂ] Obs ι} (hE : IsCP E) (h1 : E 1 = 1) :
    GKForm (E - LinearMap.id) := by
  refine ⟨?_, E, halfId ι, hE, ?_⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, h1, sub_self]
  · intro A
    rw [LinearMap.sub_apply, LinearMap.id_apply, halfId_star, sub_sub, halfId_sum]

end StationaryStates.Common
