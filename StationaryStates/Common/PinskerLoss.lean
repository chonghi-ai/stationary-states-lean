import StationaryStates.Common.PinskerSingular
import StationaryStates.Common.PinskerClip
import StationaryStates.Common.UcpFluxNorm

/-! B Proposition 4.6. A faithful initial density and an arbitrary
target density satisfy the one-step loss bound with factor √2. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem relativeEntropy_moment (ρ τ : Density ι) (hρ : ρ.mat.PosDef)
    (X : Obs ι) (hX : X.IsHermitian) :
    (X * (ρ.mat - τ.mat)).trace.re ^ 2 ≤
      2 * relativeEntropy τ ρ *
      (((τ.mat * X^2).trace.re + 2*(ρ.mat * X^2).trace.re)/3) := by
  let M := ((τ.mat * X^2).trace.re + 2*(ρ.mat * X^2).trace.re)/3
  let L := (X * (ρ.mat - τ.mat)).trace.re
  have h : ∀ t : ℝ, 0 ≤ M*(t*t) + (2*L)*t + 2*relativeEntropy τ ρ := by
    intro t
    have h := relativeEntropy_variational_semidefinite τ ρ hρ X t
    rw [hX.eq, ← sq, ← neg_sub ρ.mat τ.mat, Matrix.neg_mul, Matrix.trace_neg,
      Complex.neg_re, Matrix.trace_mul_comm _ X] at h
    unfold M L
    linarith only [h]
  have hd := discrim_le_zero h
  unfold discrim at hd
  change L^2 ≤ 2*relativeEntropy τ ρ*M
  linarith only [hd]

theorem proposition46 (ρ τ : Density ι) (hρ : ρ.mat.PosDef) (Y : Obs ι) (hY : Y.PosSemidef) :
    (Y * (ρ.mat - τ.mat)).trace.re ≤
      hsNorm (Y * CFC.sqrt ρ.mat) * Real.sqrt (2 * relativeEntropy τ ρ) := by
  obtain ⟨X,hX,hl,ht,hy⟩ := pinsker_clip ρ τ Y hY
  refine hl.trans ?_
  have hd : 0 ≤ 2 * relativeEntropy τ ρ :=
    mul_nonneg (by norm_num) (relativeEntropy_nonneg_semidefinite τ ρ hρ)
  apply le_of_sq_le_sq _ (mul_nonneg (hsNorm_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hd, hsNorm_density_sq ρ Y hY.isHermitian, mul_comm _ (2*_)]
  exact (relativeEntropy_moment ρ τ hρ X hX).trans
    (mul_le_mul_of_nonneg_left (by linarith only [ht, hy]) hd)

end StationaryStates.Common
