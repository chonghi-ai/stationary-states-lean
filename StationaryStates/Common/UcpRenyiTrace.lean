import StationaryStates.Common.UcpRenyiPair
import StationaryStates.Common.TraceDuality

/-! B v4 L1892–1904. A commutator square gives the norm comparison
needed for trace duality. No Schatten interpolation is required. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] (γ : Density ι)

theorem kmsForm_square_bound (X : Obs ι) :
    (kmsForm γ X X).re ≤ ‖X‖^2 := by
  let Q := CFC.sqrt γ.mat
  have hQ : Qᴴ = Q := (CFC.sqrt_nonneg γ.mat).posSemidef.isHermitian.eq
  have hQ2 : Q * Q = γ.mat := CFC.sqrt_mul_sqrt_self γ.mat γ.positive.nonneg
  have h := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (Q * X - X * Q)).trace_nonneg).1
  have ha : (Xᴴ * Q * (Q * X)).trace = (γ.mat * (X * Xᴴ)).trace := by
    rw [Matrix.mul_assoc Xᴴ, ← Matrix.mul_assoc Q Q X, hQ2, Matrix.trace_mul_comm Xᴴ,
      Matrix.mul_assoc]
  have hb : (Q * Xᴴ * (X * Q)).trace = (γ.mat * (Xᴴ * X)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hQ2, Matrix.mul_assoc]
  have hc : (Xᴴ * Q * (X * Q)).trace = kmsForm γ X X := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q X Q]
    rfl
  have hd : (Q * Xᴴ * (Q * X)).trace = kmsForm γ X X := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q, Matrix.mul_assoc]
    rfl
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, ha, hb, hc, hd, Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
  have he := (Complex.re_le_norm _).trans
    ((density_trace_bound γ (X * Xᴴ)).trans (norm_mul_le _ _))
  have hf := (Complex.re_le_norm _).trans
    ((density_trace_bound γ (Xᴴ * X)).trans (norm_mul_le _ _))
  rw [Matrix.l2_opNorm_conjTranspose] at he hf
  linarith

theorem renyiTwo_trace_bound (hγ : γ.mat.PosDef) (ρ : Density ι) :
    matrixTraceNorm (ρ.mat - γ.mat) ^ 2 ≤ Real.exp (renyiTwo γ ρ.mat) - 1 := by
  obtain ⟨X,hx,hn,he⟩ := matrixTraceNorm_dual (ρ.mat - γ.mat)
    (ρ.positive.isHermitian.sub γ.positive.isHermitian)
  have hp : kmsForm γ X (renyiLift γ ρ.mat - 1) = (matrixTraceNorm (ρ.mat - γ.mat) : ℂ) := by
    rw [kmsForm, hx.eq, Matrix.mul_sub, Matrix.sub_mul, renyiLift_sandwich γ hγ,
      Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ γ.positive.nonneg, Matrix.trace_mul_comm, he]
  have h := kmsForm_pair_sq γ hγ X (renyiLift γ ρ.mat - 1)
  rw [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs, renyiTwo_center γ hγ] at h
  refine h.trans (mul_le_of_le_one_left ?_ ((kmsForm_square_bound γ X).trans ?_))
  · exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (renyiTwo_nonneg γ hγ ρ))
  · exact pow_le_one₀ (norm_nonneg _) hn

theorem density_trace_distance_le_two (ρ : Density ι) :
    matrixTraceNorm (ρ.mat - γ.mat) ≤ 2 := by
  obtain ⟨X,_,hn,he⟩ := matrixTraceNorm_dual (ρ.mat - γ.mat)
    (ρ.positive.isHermitian.sub γ.positive.isHermitian)
  have h := (norm_sub_le (ρ.mat * X).trace (γ.mat * X).trace).trans
    (add_le_add ((density_trace_bound ρ X).trans hn) ((density_trace_bound γ X).trans hn))
  rwa [← Matrix.trace_sub, ← Matrix.sub_mul, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (matrixTraceNorm_nonneg _), one_add_one_eq_two] at h

end StationaryStates.Common
