import StationaryStates.Common.EntropyPositive
import StationaryStates.Common.SechPair

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set
open Complex hiding exp log cos sin cosh sinh
variable {c y : ℝ}
variable {β s : ℝ}

def sechScale (β c ν u : ℝ) : ℂ :=
  (exp (c*(ν/(2*π/β))):ℂ) * sechContour (ν/(2*π/β)) ((↑((2*π/β)*u) : ℂ)+c*I)

theorem sechScale_integrable (hβ : 0 < β) (hc : |c| < π/2) (ν : ℝ) :
    Integrable (sechScale β c ν) volume :=
  ((sechContour_integrable (ν/(2*π/β)) hc).comp_mul_left'
    (show (2*π/β) ≠ 0 by positivity)).const_mul _

theorem sechScale_integral (hβ : 0 < β) (hc : |c| < π/2) (ν : ℝ) :
    (∫ u, sechScale β c ν u) =
    ((exp (c*(ν/(2*π/β))) * (β/2) / cosh (β*ν/4) : ℝ):ℂ) := by
  unfold sechScale
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun x : ℝ => sechContour (ν/(2*π/β)) (x+c*I)) (2*π/β),
    abs_of_pos (by positivity : 0 < (2*π/β)⁻¹),sechContour_shift _ hc,
    show π*(ν/(2*π/β))/2=β*ν/4 by field_simp;ring,
    real_smul, ← ofReal_div, ← ofReal_mul, ← ofReal_mul]
  congr 1
  have := cosh_pos (β*ν/4)
  field_simp

theorem entropyP_scaled (hβ : 0 < β) (hs : |s| < 1/2) (ν t : ℝ) :
    (entropyP β s t:ℂ) * Complex.exp (I*t*ν) =
      (((2*β)⁻¹:ℝ):ℂ) *
        (sechScale β (π*s) ν t + sechScale β (-(π*s)) ν t) := by
  let a := 2*π/β
  have he : (I : ℂ) * ((a*t:ℝ):ℂ) * ((ν/a:ℝ):ℂ) = I*t*ν := by
    have ha : a ≠ 0 := by unfold a; positivity
    have h := Complex.ofReal_ne_zero.mpr ha
    push_cast
    field_simp
  rw [sechScale,sechScale,sechModulate,sechModulate,← add_mul,← mul_assoc,
    ofReal_neg,sechPair ((2*π/β)*t) (entropyAngle hs),show I * (((2*π/β)*t:ℝ):ℂ) * ((ν/(2*π/β):ℝ):ℂ) = I*t*ν from he,← ofReal_ofNat 4,← ofReal_mul,← ofReal_div,← ofReal_mul]
  congr 2
  rw [entropyP,show 2*π/β*t=2*π*t/β by ring,
    show 4*π*t/β = 2*(2*π*t/β) by ring, mul_assoc 2 π s]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end StationaryStates.Common
