import StationaryStates.Common.UcpPredual
import StationaryStates.Common.OrbitRelative
import StationaryStates.Common.OrbitPreFaithful

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem densityPairing_upper (σ : Density ι) {X : Obs ι} {b : ℝ}
    (h : X ≤ b • (1 : Obs ι)) : (σ.mat * X).trace.re ≤ b := by
  have hh := (Complex.nonneg_iff.mp (posSemidef_trace_product σ.positive
    (sub_nonneg.mpr h).posSemidef)).1
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,σ.normalized,Complex.real_smul,mul_one,Complex.ofReal_re] at hh
  exact sub_nonneg.mp hh

theorem relativeEntropy_le [Nonempty ι] {q n : ℕ} [NeZero q] (σ γ : Density ι) (β S : ℝ)
    (hβ : 0 ≤ β) (hS : 0 ≤ S) (hσ : σ.mat.PosDef)
    (hγ : gibbsLowerWeight q n β S • (1 : Obs ι) ≤ γ.mat) :
    relativeEntropy σ γ ≤ (n : ℝ) * gibbsVolumeRate q β S := by
  obtain ⟨c,hc,hs⟩ := density_positive_scalar σ hσ
  have hp := (density_log_window σ hc (le_max_left 0 (-Real.log c))
    (le_max_right _ _) hs).1
  have hr := gibbsVolumeRate_nonneg (q := q) hβ hS
  have hd := (density_log_window γ (gibbsLowerWeight_pos _ _ _) (mul_nonneg hr (Nat.cast_nonneg n))
    (gibbsLowerWeight_log n β S).le hγ).2.1
  rw [mul_comm]
  apply densityPairing_upper
  rw [entropyX,sub_eq_add_neg]
  exact (add_le_of_nonpos_left (neg_nonneg.mp hp)).trans hd

end StationaryStates.Common
