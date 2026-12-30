import StationaryStates.Common.EntropyScale

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyP_integrable (hβ : 0 < β) (hs : |s| < 1/2) :
    Integrable (entropyP β s) volume := by
  have h := entropyAngle hs
  have hn : |-(π*s)| < π/2 := by rwa [abs_neg]
  have hi := ((sechScale_integrable hβ h 0).add
    (sechScale_integrable hβ hn 0)).const_mul (((2*β)⁻¹:ℝ):ℂ)
  refine hi.re.congr (Eventually.of_forall fun t => ?_)
  simpa using (congrArg Complex.re (entropyP_scaled hβ hs 0 t)).symm

theorem entropyP_hat (hβ : 0 < β) (hs : |s| < 1/2) (ν : ℝ) :
    kernelHat (fun t => (entropyP β s t:ℂ)) ν =
      ((cosh (β*s*ν/2) / (2*cosh (β*ν/4)) : ℝ):ℂ) := by
  have h := entropyAngle hs
  have hn : |-(π*s)| < π/2 := by rwa [abs_neg]
  simp_rw [kernelHat,entropyP_scaled hβ hs]
  rw [integral_const_mul,integral_add (sechScale_integrable hβ h ν)
    (sechScale_integrable hβ hn ν), sechScale_integral hβ h,sechScale_integral hβ hn,
    ← Complex.ofReal_add,← Complex.ofReal_mul, Complex.ofReal_inj,neg_mul,
    show π*s*(ν/(2*π/β)) = β*s*ν/2 by field_simp,cosh_eq (β*s*ν/2)]
  have := cosh_pos (β*ν/4)
  field_simp

theorem entropyP_mass (hβ : 0 < β) (hs : |s| < 1/2) :
    (∫ t, entropyP β s t) = 1/2 := by
  apply Complex.ofReal_injective
  simpa [kernelHat,integral_complex_ofReal] using entropyP_hat hβ hs 0

end StationaryStates.Common
