import StationaryStates.Common.OrbitTestKernel
import StationaryStates.Common.TraceSpectrum

/-! The half-shifted filters are adjoints, so the matrix entering the
trace norm is skew-Hermitian. Rotation by i gives a Hermitian trace test. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem defectKernel_reverse (β κ r ν : ℝ) (hκ : 0 < κ) :
    star (kernelHat (defectKernel β κ r) (-ν)) =
      kernelHat (defectKernel (-β) κ r) ν := by
  rw [defectKernel_fourier _ _ _ _ hκ, defectKernel_fourier _ _ _ _ hκ,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul Complex.I, neg_mul_neg]
  simp only [fHat, wHat, neg_sq, neg_neg, neg_mul_neg, zero_mul]

theorem boxAverage_defect_adjoint (β κ r : ℝ) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (A : Obs ι) (ha : A.IsHermitian) :
    (boxAverage H (defectKernel β κ r) A)ᴴ =
      boxAverage H (defectKernel (-β) κ r) A := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [basisChange_adjoint,
    boxAverage_spectral H hH _ (defectKernel_integrable _ _ _ hκ),
    boxAverage_spectral H hH _ (defectKernel_integrable _ _ _ hκ)]
  ext i j
  simp only [Matrix.conjTranspose_apply, energyFilter, Matrix.of_apply, StarMul.star_mul,
    (basisChange_hermitian hH.eigenvectorUnitary ha).apply]
  rw [← neg_sub (hH.eigenvalues i), defectKernel_reverse β κ r _ hκ, mul_comm]

theorem matrixTraceNorm_pair_skew (A : Obs ι) (ha : Aᴴ = -A) (B : Obs ι) :
    ‖(A * B).trace‖ ≤ matrixTraceNorm A * ‖B‖ := by
  have hi : (Complex.I • A).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, ha, Complex.star_def, Complex.conj_I, neg_smul,
      smul_neg, neg_neg]
  have he : (Complex.I • A)ᴴ * (Complex.I • A) = Aᴴ * A := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hn := matrixTraceNorm_pair _ hi B
  rwa [Matrix.smul_mul, Matrix.trace_smul, norm_smul, Complex.norm_I, one_mul,
    matrixTraceNorm, he] at hn

end StationaryStates.Common
