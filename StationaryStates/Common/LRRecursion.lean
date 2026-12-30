import StationaryStates.Common.LRSpeed
import StationaryStates.Common.LRClusterSplit

/-! Bound the evolution difference of the active Hamiltonian by applying
the smaller-distance induction hypothesis to each of its interaction terms. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

open Matrix

theorem boxEvolution_sum {ι α : Type} [Fintype ι] [DecidableEq ι] (H : Obs ι)
    (t : ℝ) (Z : Finset α) (B : α → Obs ι) :
    boxEvolution H t (∑ z ∈ Z, B z) = ∑ z ∈ Z, boxEvolution H t (B z) := by
  simp only [boxEvolution, Matrix.mul_sum, Matrix.sum_mul]

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
  {D D' : Finset (Fin d → ℤ)} (h : D ⊆ D') (R : ℕ) (S : ℝ)

def lrAtDistance (i : ℕ) : Prop :=
  ∀ {X : Finset (Fin d → ℤ)}, X.Nonempty → ∀ (hX : X ⊆ D),
    (∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) →
    ∀ (t : ℝ) (A : LocalObs X q),
    let B := regionEmbed (hX.trans h) q A
    ‖boxEvolution (boxHamiltonian D' q Φ) t B -
      boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t B‖ ≤
      2 * Real.exp R * (X.card:ℝ) * ‖A‖ * Real.exp (1 * (propagationSpeed d R S * |t| - i))

theorem active_difference (hr : InteractionRange Φ R) (ht : SiteStrength Φ S)
    {i : ℕ} (hi : R < i) (ih : lrAtDistance Φ h R S (i-R))
    {X : Finset (Fin d → ℤ)} (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y)
    (t : ℝ) :
    let P := ∑ Z ∈ activeTerms Φ X D, ambientInteraction Φ D' Z
    ‖boxEvolution (boxHamiltonian D' q Φ) t P -
      boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t P‖ ≤
      interactionBudget d R i S (X.card:ℝ) * Real.exp (propagationSpeed d R S * |t|) := by
  dsimp only
  rw [boxEvolution_sum, boxEvolution_sum, ← Finset.sum_sub_distrib]
  let b := 2 * Real.exp R * (2*(R:ℝ)+1)^d *
    Real.exp (1 * (propagationSpeed d R S * |t| - ((i-R:ℕ):ℝ)))
  have hb : 0 ≤ b := by unfold b; positivity
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ Z ∈ activeTerms Φ X D, b * ‖Φ Z‖) ?_ ?_)
  · refine Finset.sum_le_sum fun Z hZ => ?_
    obtain ⟨hzD, hn, hsize⟩ := activeTerms_spec Φ hr hZ
    rw [ambientInteraction, dif_pos (hzD.trans h)]
    refine (ih hn hzD (activeTerms_far Φ hr hi hz hZ) t (Φ Z)).trans ?_
    unfold b
    rw [mul_right_comm _ (Real.exp _) ‖Φ Z‖]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity))
        (norm_nonneg _)) (Real.exp_pos _).le
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (activeTerms_sum Φ ht X D) hb).trans_eq ?_
    unfold b interactionBudget
    rw [one_mul, sub_eq_add_neg, Real.exp_add]
    ring

end StationaryStates.Common
