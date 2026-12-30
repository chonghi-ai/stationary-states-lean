import StationaryStates.Common.IncidentEvolution

/-! The omitted Hamiltonian commutes with the actual filtered observables,
hence with X. This also controls the second evolution, in the definition of K. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {H B A : Obs ι}

theorem commute_boxAverage (hH : H.IsHermitian) (h : Commute B H)
    (ha : Commute B A) (φ : ℝ → ℂ) (hφ : Integrable φ volume) :
    Commute B (boxAverage H φ A) := by
  let L := (LinearMap.mulLeft ℝ B).toContinuousLinearMap
  let R := (LinearMap.mulRight ℝ B).toContinuousLinearMap
  have hi := boxEvolution_weighted_integrable H hH φ hφ A
  change L (∫ t, φ t • boxEvolution H t A) = R (∫ t, φ t • boxEvolution H t A)
  rw [← L.integral_comp_comm hi, ← R.integral_comp_comm hi]
  apply integral_congr_ae
  exact ae_of_all _ fun t => ((commute_boxEvolution h ha t).smul_right (φ t)).eq

theorem boxAverage_drop_commuting (h : Commute H B) (ha : Commute B A) (φ : ℝ → ℂ) :
    boxAverage (H + B) φ A = boxAverage H φ A := by
  simp only [boxAverage, boxEvolution_drop_commuting h ha]

theorem commute_boxJump (β κ : ℝ) (hκ : 0 < κ) (hH : H.IsHermitian)
    (h : Commute B H) (ha : Commute B A) (s : ℝ) :
    Commute B (boxJump β κ s H A) :=
  commute_boxEvolution h (commute_boxAverage hH h ha _ (fKernel_integrable β κ hκ)) s

theorem boxJump_drop_commuting (β κ : ℝ) (hκ : 0 < κ) (hH : H.IsHermitian)
    (h : Commute H B) (ha : Commute B A) (s : ℝ) :
    boxJump β κ s (H + B) A = boxJump β κ s H A := by
  rw [boxJump, boxJump, boxAverage_drop_commuting h ha]
  exact boxEvolution_drop_commuting h
    (commute_boxAverage hH h.symm ha _ (fKernel_integrable β κ hκ)) s

theorem commute_boxX (β κ : ℝ) (hκ : 0 < κ) (hH : H.IsHermitian) (hB : B.IsHermitian)
    (h : Commute B H) (S : α → Obs ι) (hs : ∀ a, Commute B (S a)) :
    Commute B (boxX β κ H S) := by
  unfold boxX
  refine Commute.sum_right _ _ _ fun a _ => ?_
  have hj := commute_boxJump β κ hκ hH h (hs a) 0
  refine Commute.mul_right ?_ hj
  rw [← Matrix.star_eq_conjTranspose]
  exact Commute.star_right (by rw [Matrix.star_eq_conjTranspose, hB.eq]; exact hj)

theorem boxX_drop_commuting (β κ : ℝ) (hκ : 0 < κ) (hH : H.IsHermitian)
    (h : Commute H B) (S : α → Obs ι) (hs : ∀ a, Commute B (S a)) :
    boxX β κ (H + B) S = boxX β κ H S := by
  unfold boxX
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [boxJump_drop_commuting β κ hκ hH h (hs a)]

theorem boxK_drop_commuting (β κ : ℝ) (hκ : 0 < κ) (hH : H.IsHermitian) (hB : B.IsHermitian)
    (h : Commute H B) (S : α → Obs ι) (hs : ∀ a, Commute B (S a)) :
    boxK β κ (H + B) S = boxK β κ H S := by
  rw [boxK, boxK, boxX_drop_commuting β κ hκ hH h S hs]
  exact boxAverage_drop_commuting h (commute_boxX β κ hκ hH hB h.symm S hs) _

end StationaryStates.Common
