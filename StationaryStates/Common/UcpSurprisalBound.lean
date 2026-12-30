import StationaryStates.Common.UcpSurprisalMixed
import StationaryStates.Common.UcpSurprisalScalar
import StationaryStates.Common.UcpFluxNorm

/-! The finite-dimensional second moment bound for any comparison matrix
dominating the state, before choosing the tensor marginal in B Lemma 5.1. -/
noncomputable section
namespace StationaryStates.Common
open Matrix Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem surprisal_moment_line (σ P : Obs ι) (hσ : σ.PosDef) (hp : P.PosDef) (T : ℝ) (ht : 0 ≤ T) :
    (σ * entropyX P σ ^ 2).trace.re ≤ σ.trace.re * log (T + exp 1)^2 +
      (2 * log (T + exp 1) / (T + exp 1)) * (P.trace.re - σ.trace.re*T) +
      (4 / exp 1^2) * (matrixPower P (-1) * (σ * σ)).trace.re := by
  let U := hp.isHermitian.eigenvectorUnitary
  let V := hσ.isHermitian.eigenvectorUnitary
  let x := hp.isHermitian.eigenvalues
  let y := hσ.isHermitian.eigenvalues
  have hx := box_diagonal P hp.isHermitian
  have hy := box_diagonal σ hσ.isHermitian
  rw [surprisal_pair_log U V P σ x y hx hy hp hσ,surprisal_pair_left U V P x hx,
    surprisal_pair_right U V σ y hy,surprisal_pair_inverse U V P σ x y hx hy hp]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (surprisal_scalar (x i) (y j) T
    (hp.eigenvalues_pos i) (hσ.eigenvalues_pos j) ht) (surprisal_pair_weight U V i j)
  exact h.trans_eq (by ring)

theorem surprisal_moment (σ : Density ι) (P : Obs ι)
    (hσ : σ.mat.PosDef) (hle : σ.mat ≤ P) :
    (σ.mat * entropyX P σ.mat ^ 2).trace.re ≤
      log (P.trace.re + exp 1)^2 + 4 / exp 1^2 := by
  have hp := posDef_of_matrix_le hσ hle
  have ht := (Complex.nonneg_iff.mp hp.posSemidef.trace_nonneg).1
  have h := surprisal_moment_line σ.mat P hσ hp _ ht
  rw [σ.normalized,Complex.one_re,one_mul,one_mul,sub_self,mul_zero,add_zero] at h
  exact h.trans (add_le_add (le_refl _) (mul_le_of_le_one_right
    (by positivity) (surprisal_inverse_trace σ P hσ hle)))

theorem surprisal_bound (σ : Density ι) (P : Obs ι) (hσ : σ.mat.PosDef) (hle : σ.mat ≤ P) :
    (entropyX P σ.mat).PosSemidef ∧
      hsNorm (entropyX P σ.mat * CFC.sqrt σ.mat)^2 ≤
        log (P.trace.re + exp 1)^2 + 4 / exp 1^2 := by
  have h := surprisal_nonneg hσ hle
  exact ⟨h,(hsNorm_density_sq σ _ h.isHermitian).trans_le (surprisal_moment σ P hσ hle)⟩

end StationaryStates.Common
