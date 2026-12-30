import StationaryStates.Common.GKStep
import StationaryStates.Common.CPContract

/-! Unital, completely positive and contractive flows for finite Lindblad generators. -/

noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Obs ι →ₗ[ℂ] Obs ι}

theorem gkForm_unital (hL : GKForm L) (t : ℝ) : opExp t L 1 = 1 :=
  opExp_fixed t L 1 hL.1

theorem gkForm_cp (hL : GKForm L) {t : ℝ} (ht : 0 ≤ t) : IsCP (opExp t L) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have he : opExp t L = 0 := LinearMap.ext fun X => Subsingleton.elim _ _
    rw [he]
    exact isCP_zero ι
  obtain ⟨_, J, K, hJ, hJK⟩ := hL
  exact isCP_of_tendsto (L := fun n => gkStep L K ((n : ℝ)⁻¹ * t) ^ n)
    (fun n => (gkStep_cp K hJ hJK (mul_nonneg (inv_nonneg.mpr n.cast_nonneg) ht)).pow n)
    (fun X => gkStep_limit L K X t)

theorem gkForm_contract (hL : GKForm L) {t : ℝ} (ht : 0 ≤ t) (A : Obs ι) :
    ‖opExp t L A‖ ≤ ‖A‖ :=
  (gkForm_cp hL ht).norm_le (gkForm_unital hL t) A

/-- Any finite subfamily, including the empty one, with no commutation hypothesis. -/
theorem gkForm_sum_flow {α : Type} (s : Finset α) (F : α → Obs ι →ₗ[ℂ] Obs ι)
    (hF : ∀ i ∈ s, GKForm (F i)) {t : ℝ} (ht : 0 ≤ t) :
    let T := opExp t (∑ i ∈ s, F i)
    T 1 = 1 ∧ IsCP T ∧ ‖T.toContinuousLinearMap‖ ≤ 1 := by
  have h := gkForm_sum s F hF
  exact ⟨gkForm_unital h t, gkForm_cp h ht,
    (opExp_opNorm_le_one_iff _ t).mpr (gkForm_contract h ht)⟩

end StationaryStates.Common
