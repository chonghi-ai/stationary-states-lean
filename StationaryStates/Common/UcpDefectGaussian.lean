import StationaryStates.Common.DirichletThermal
import StationaryStates.Common.OrbitTestKernel

/-! Exact shifted Gaussian averages for the quarter- and half-time tests of A §5. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem entropy_average_integrable (κ : ℝ) (H : Obs ι) (hH : H.IsHermitian) (S : Obs ι)
    (φ : ℝ → ℂ) (hi : Integrable φ volume) :
    Integrable (fun u => φ u • boxJump 0 κ u H S) volume :=
  obs_l2_integrable (boxEvolution_weighted_integrable H hH φ hi _)

theorem defectKernel_jump (δ κ r : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : Obs ι) : boxAverage H (defectKernel δ κ r) S =
      boxJump (2*δ) (defectWidth κ) r H S := by
  rw [boxAverage,obs_integral_eq_l2,boxJump_shift _ _ (defectWidth_pos hκ) H hH,
    ← integral_add_right_eq_self (fun t => defectKernel δ κ r t • boxEvolution H t S) r]
  simp only [defectKernel,add_sub_cancel_right]

theorem defectKernel_average (δ κ r : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : Obs ι) :
    (∫ u, fKernel δ 1 (u-r) • boxJump 0 κ u H S) =
      boxAverage H (defectKernel (δ/2) κ r) S := by
  have he : (∫ u, fKernel δ 1 (u-r) • boxJump 0 κ u H S) =
      boxAverage H (fun u => fKernel δ 1 (u-r)) (boxAverage H (fKernel 0 κ) S) :=
    (obs_integral_eq_l2 _).symm
  rw [he]
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [boxAverage_spectral H hH _ ((fKernel_integrable δ 1 zero_lt_one).comp_sub_right r),
    boxAverage_spectral H hH _ (fKernel_integrable 0 κ hκ),
    boxAverage_spectral H hH _ (defectKernel_integrable _ _ _ hκ)]
  ext i j : 2
  have hf (ν : ℝ) : fHat δ 1 ν = wHat ν * Real.exp (-(δ/2)*ν/2) := by
    rw [wHat,fHat,← Real.exp_add]
    congr 1
    ring
  simp only [energyFilter,Matrix.of_apply,kernelHat_shift,fKernel_fourier δ 1 zero_lt_one,
    fKernel_fourier 0 κ hκ,defectKernel_fourier _ _ _ _ hκ,hf,Complex.ofReal_mul]
  ring

theorem defectKernel_zero_average (κ r : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : Obs ι) :
    (∫ u, gaussianKernel (u-r) • boxJump 0 κ u H S) =
      boxAverage H (defectKernel 0 κ r) S := by
  simpa [fKernel] using defectKernel_average 0 κ r hκ H hH S

variable [Nonempty ι]

theorem thermalConj_defectKernel (β κ r s : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : Obs ι) :
    thermalConj (boxGibbs β H hH).mat s (boxAverage H (defectKernel 0 κ r) S) =
      boxAverage H (defectKernel (2*β*s) κ r) S := by
  rw [defectKernel_jump _ _ _ hκ H hH, mul_zero,
    thermalConj_boxJump β _ (defectWidth_pos hκ) H hH,defectKernel_jump _ _ _ hκ H hH,
    show 4*β*s = 2*(2*β*s) by ring]

theorem thermalConj_defect_average (β κ r s : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : Obs ι) :
    (∫ u, fKernel (4*β*s) 1 (u-r) • boxJump 0 κ u H S) =
      thermalConj (boxGibbs β H hH).mat s (boxAverage H (defectKernel 0 κ r) S) := by
  rw [defectKernel_average _ _ _ hκ H hH,thermalConj_defectKernel _ _ _ _ hκ H hH,
    show 4*β*s/2 = 2*β*s by ring]

end StationaryStates.Common
