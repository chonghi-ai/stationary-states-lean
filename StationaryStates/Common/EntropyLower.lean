import StationaryStates.Common.EntropyIntegrand

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyQ_lower (hβ : 0 < β) (hs : |s| < 1/2) (u : ℝ) :
    (gaussianKernel (|u|+β)).re / 4 ≤ entropyQ β s u := by
  let w := (gaussianKernel (|u|+β)).re
  have ht := entropyQ_integrand hβ hs u
  have he := (entropyEnvelope_integrable hβ).const_mul w
  have hi := integral_mono ((entropyP_integrable hβ hs).const_mul w) (ht.add he)
    (entropyQ_local_bound hβ hs u)
  rw [integral_const_mul,entropyP_mass hβ hs,integral_add' ht he,integral_const_mul] at hi
  have hpos : 0 < w := gaussianKernel_re_pos _
  have hb := mul_le_mul_of_nonneg_left (entropyEnvelope_mass hβ) hpos.le
  change w/4 ≤ ∫ t, (gaussianKernel (u-t)).re * entropyP β s t
  linarith

theorem entropyQ_pos (hβ : 0 < β) (hs : |s| < 1/2) (u : ℝ) :
    0 < entropyQ β s u :=
  (div_pos (gaussianKernel_re_pos _) (by norm_num : (0:ℝ)<4)).trans_le
    (entropyQ_lower hβ hs u)

end StationaryStates.Common
