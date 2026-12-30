import StationaryStates.Common.OrbitDensityMix
import StationaryStates.Common.OrbitVolume
import StationaryStates.Common.UcpEntropy

/-! The two logarithms of the regularized input have a common spectral
window. Its width, linear in volume, suffices for entropy production to
vanish under exponential locality. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def volumeMixWeight (n : ℕ) := Real.exp (-(n : ℝ))

theorem volumeMix_pos (n : ℕ) : 0 < volumeMixWeight n := Real.exp_pos _

theorem volumeMix_le_one (n : ℕ) : volumeMixWeight n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))

omit [DecidableEq ι] in
def volumeMix (ρ γ : Density ι) (n : ℕ) : Density ι :=
  densityMix ρ γ (volumeMixWeight n) (volumeMix_pos n).le (volumeMix_le_one n)

theorem volumeMix_diff (ρ γ : Density ι) (n : ℕ) (A : Obs ι) :
    ‖((volumeMix ρ γ n).mat * A).trace - (ρ.mat * A).trace‖ ≤
      2 * volumeMixWeight n * ‖A‖ :=
  densityMix_diff _ _ _ _ _ _

theorem volumeMix_window [Nonempty ι] (ρ γ : Density ι) {q : ℕ} [NeZero q] {n : ℕ}
    {β S : ℝ} (hβ : 0 ≤ β) (hS : 0 ≤ S)
    (hγ : gibbsLowerWeight q n β S • (1 : Obs ι) ≤ γ.mat) :
    (volumeMix ρ γ n).mat.PosDef ∧
      ‖entropyX (volumeMix ρ γ n).mat γ.mat‖ ≤ (1 + gibbsVolumeRate q β S) * n := by
  have hc := gibbsLowerWeight_pos (q := q) n β S
  have hrate := gibbsVolumeRate_nonneg (q := q) hβ hS
  let b := (1 + gibbsVolumeRate q β S) * n
  have hb : 0 ≤ b := by unfold b; positivity
  have hσ := densityMix_lower ρ γ _ (volumeMix_pos n).le (volumeMix_le_one n) hγ
  have hw : -Real.log (volumeMixWeight n * gibbsLowerWeight q n β S) = b := by
    rw [Real.log_mul (volumeMix_pos n).ne' hc.ne',neg_add,volumeMixWeight, Real.log_exp,
      neg_neg,gibbsLowerWeight_log]
    unfold b
    ring
  have h₁ := (density_log_window _ (mul_pos (volumeMix_pos n) hc) hb hw.le hσ).2.2
  have h₂ := (density_log_window _ hc hb (by
    rw [gibbsLowerWeight_log]; unfold b; rw [add_mul]; exact le_add_of_nonneg_left (by positivity)) hγ).2.2
  refine ⟨posDef_of_positive_scalar_lower (mul_pos (volumeMix_pos n) hc) hσ,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((-b/2) • (1 : Obs ι)) _).trans
    ((add_le_add h₁ ((norm_sub_rev _ _).le.trans h₂)).trans_eq (add_halves b))

end StationaryStates.Common
