import StationaryStates.Common.DirichletWeight

/-! B Lemma 4.2(b). Switching both jump tilts at once exactly offsets
conjugating the drift kernel at the sum of their two gaps. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

theorem kKernel_star_fourier (ν : ℝ) :
    kernelHat (fun u => star (kKernel β u)) ν = (kHat β (-ν) : ℂ) := by
  have he : kernelHat (fun u => star (kKernel β u)) ν =
      star (kernelHat (kKernel β) (-ν)) := by
    rw [kernelHat, kernelHat, Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with u
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, neg_mul_neg]
  rw [he, kKernel_fourier, Complex.star_def, Complex.conj_ofReal]

theorem kKernel_star_integrable :
    Integrable (fun u => star (kKernel β u)) volume :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp (kKernel_integrable β)

def fluxWeight (φ : ℝ → ℂ) (b κ ν μ : ℝ) :=
  kernelHat φ (ν+μ) * ((fHat b κ ν * fHat b κ μ : ℝ) : ℂ)

theorem fluxWeight_balance (ν μ : ℝ) :
    fluxWeight (fun u => star (kKernel β u)) β κ ν μ =
      fluxWeight (kKernel β) (-β) κ ν μ := by
  rw [fluxWeight, fluxWeight, kKernel_star_fourier, kKernel_fourier, kHat_balance β (ν+μ),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have he : fHat β κ ν * fHat β κ μ =
      Real.exp (-β*(ν+μ)/2) * (fHat (-β) κ ν * fHat (-β) κ μ) := by
    unfold fHat
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he, mul_left_comm, mul_assoc]

end StationaryStates.Common
