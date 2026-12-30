import StationaryStates.Common.MixingTimes

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.Elementwise
open Filter Topology UniformSpace

variable {ι : Type} [Fintype ι]

theorem opExp_time_scale (t a : ℝ) (P L : Obs ι →ₗ[ℂ] Obs ι)
    (h : ∀ X, P X = (a:ℂ) • L X) : opExp t P = opExp (a*t) L := by
  have he : (t:ℂ) • P.toContinuousLinearMap =
      ((a*t:ℝ):ℂ) • L.toContinuousLinearMap := by
    ext1 A
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
    change (t:ℂ) • P A = ((a*t:ℝ):ℂ) • L A
    rw [h,smul_smul,Complex.ofReal_mul,mul_comm]
  rw [opExp,opExp,he]

end StationaryStates.Common

