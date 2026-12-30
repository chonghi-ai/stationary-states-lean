import StationaryStates.Batch42

/-! B Lemma 3.2. Insert one and the same intermediate observable into
the two evolutions before applying the drift kernel. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

open scoped Matrix.Norms.Elementwise in
theorem boxAverage_sub (H : Obs ι) (hH : H.IsHermitian)
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (X Y : Obs ι) :
    boxAverage H φ (X - Y) = boxAverage H φ X - boxAverage H φ Y := by
  unfold boxAverage
  rw [← integral_sub (boxEvolution_weighted_integrable H hH φ hφ X)
    (boxEvolution_weighted_integrable H hH φ hφ Y)]
  simp only [boxEvolution, mul_sub, sub_mul, smul_sub]

open scoped Matrix.Norms.L2Operator

theorem drift_delta_le (β κ : ℝ) (H' H : Obs ι)
    (hH' : H'.IsHermitian) (hH : H.IsHermitian) (S : α → Obs ι)
    (X : Obs ι) (B D : ℝ) (h1 : ‖boxX β κ H' S - X‖ ≤ B)
    (h2 : ‖boxX β κ H S - X‖ ≤ B)
    (h3 : ‖boxAverage H' (kKernel β) X - boxAverage H (kKernel β) X‖ ≤ D) :
    ‖boxK β κ H' S - boxK β κ H S‖ ≤ 2 * kernelMass (kKernel β) * B + D := by
  have hk := kKernel_integrable β
  have h (G : Obs ι) (hG : G.IsHermitian) (hX : ‖boxX β κ G S - X‖ ≤ B) :
      ‖boxK β κ G S - boxAverage G (kKernel β) X‖ ≤ kernelMass (kKernel β) * B := by
    rw [boxK, ← boxAverage_sub G hG _ hk]
    exact (boxAverage_norm_le G hG _ hk _).trans
      (mul_le_mul_of_nonneg_left hX (kernelMass_nonneg _))
  have hsplit : boxK β κ H' S - boxK β κ H S =
      ((boxK β κ H' S - boxAverage H' (kKernel β) X) -
        (boxK β κ H S - boxAverage H (kKernel β) X)) +
        (boxAverage H' (kKernel β) X - boxAverage H (kKernel β) X) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add
    (norm_sub_le_of_le (h H' hH' h1) (h H hH h2)) h3).trans_eq (by ring))

end StationaryStates.Common
