import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import StationaryStates.Common.SechChange

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set

def sechArg (ν : ℝ) : ℂ := (1 + Complex.I * ν)/2

theorem sechBeta_eval (ν : ℝ) :
    Complex.betaIntegral (sechArg ν) (1-sechArg ν) =
      (π:ℂ) / (cosh (π*ν/2) : ℝ) := by
  have h : 0 < (sechArg ν).re := by norm_num [sechArg]
  have g : 0 < (1 - sechArg ν).re := by norm_num [sechArg]
  have a := Complex.Gamma_mul_Gamma_eq_betaIntegral h g
  rw [Complex.Gamma_mul_Gamma_one_sub,show sechArg ν + (1-sechArg ν) = 1 by ring,
    Complex.Gamma_one,one_mul] at a
  rw [← a,show (π:ℂ)*sechArg ν = π/2 - (-((π*ν/2 : ℝ) : ℂ)) * Complex.I by
    unfold sechArg; push_cast; ring,Complex.sin_pi_div_two_sub,Complex.cos_mul_I,
    Complex.cosh_neg,Complex.ofReal_cosh]

theorem sechChange_log (x : ℝ) :
    log (sechChange x) = 2*x - log (1+exp (2*x)) ∧
      log (1-sechChange x) = -log (1+exp (2*x)) := by
  unfold sechChange
  rw [log_div (by positivity) (by positivity),log_exp,
    show 1 - exp (2*x)/(1+exp (2*x)) = (1+exp (2*x))⁻¹ by field_simp; ring,
    log_inv]
  exact ⟨rfl,rfl⟩

end StationaryStates.Common
