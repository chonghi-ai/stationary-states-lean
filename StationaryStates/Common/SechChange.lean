import StationaryStates.Common.EntropyKernels

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set

def sechChange (x : ℝ) : ℝ := exp (2*x)/(1+exp (2*x))

theorem sechChange_mem (x : ℝ) : sechChange x ∈ Ioo (0:ℝ) 1 := by
  unfold sechChange
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  linarith

theorem sechChange_image : sechChange '' univ = Ioo (0:ℝ) 1 := by
  ext x
  refine ⟨fun ⟨a,_,e⟩ => e ▸ sechChange_mem a, fun hx => ?_⟩
  obtain ⟨hp,hq⟩ := hx
  have hr : 0 < 1-x := sub_pos.mpr hq
  refine ⟨log (x/(1-x))/2,mem_univ _,?_⟩
  rw [sechChange,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log (by positivity)]
  field_simp
  ring

theorem sechChange_mono : Monotone sechChange := by
  intro a b hab
  unfold sechChange
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [exp_le_exp.mpr (show 2*a ≤ 2*b by linarith)]

theorem sechChange_deriv (x : ℝ) :
    HasDerivAt sechChange (2*exp (2*x)/(1+exp (2*x))^2) x := by
  have h := ((hasDerivAt_id' x).const_mul 2).exp
  unfold sechChange
  convert h.div (h.const_add 1) (by dsimp; positivity) using 1
  dsimp
  ring

end StationaryStates.Common
