import StationaryStates.Common.SechLine

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set
open Complex hiding exp log cos sin cosh sinh
variable {c y : ℝ}

def sechVertical (ν c x : ℝ) : ℂ :=
  ∫ y : ℝ in (0:ℝ)..c, sechContour ν (x+y*I)

theorem sechVertical_vanish (ν : ℝ) (hc : |c| < π/2) (x : ℝ → ℝ)
    (hx : Tendsto (fun T => |x T|) atTop atTop) :
    Tendsto (fun T : ℝ => sechVertical ν c (x T)) atTop (𝓝 0) := by
  have hg : Tendsto (fun T : ℝ => exp (-1 * |x T|)) atTop (𝓝 0) := by
    simp only [neg_one_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp hx
  have h := (hg.mul_const (2 * exp (|c| * |ν|) / cos c)).mul_const |c|
  rw [zero_mul,zero_mul] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun T => norm_nonneg _) ?_
  intro T
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := c) (f := fun y : ℝ => sechContour ν (x T+y*I))
    (fun y hy => sechContour_bound ν (x T) hc (kContour_strip_segment (uIoc_subset_uIcc hy)))

theorem sechContour_rectangle (ν : ℝ) (hc : |c| < π/2) (T : ℝ) :
    ((∫ x : ℝ in -T..T, sechContour ν x) -
      (∫ x : ℝ in -T..T, sechContour ν (x + c * I))) +
      I * sechVertical ν c T - I * sechVertical ν c (-T) = 0 := by
  have hd : DifferentiableOn ℂ (sechContour ν) (uIcc (-T) T ×ℂ uIcc (0 : ℝ) c) := by
    intro z hz
    exact (sechContour_diff ν z
      ((kContour_strip_segment hz.2).trans_lt hc)).differentiableWithinAt
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (sechContour ν)
    (-(T : ℂ)) (T + c * I) (by simpa using hd)
  simpa [sechVertical, smul_eq_mul] using hr

theorem sechContour_shift (ν : ℝ) (hc : |c| < π/2) :
    (∫ x : ℝ, sechContour ν (x+c*I)) = (π:ℂ) / (cosh (π*ν/2) : ℝ) := by
  have hi : Integrable (fun x : ℝ => sechContour ν x) volume := by
    simpa using sechContour_integrable ν (c:=0) (by simp [pi_pos])
  have h₀ := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h₁ := intervalIntegral_tendsto_integral (sechContour_integrable ν hc)
    tendsto_neg_atTop_atBot tendsto_id
  have h₂ := (sechVertical_vanish ν hc id tendsto_abs_atTop_atTop).const_mul I
  have h₃ := (sechVertical_vanish ν hc (fun T => -T)
    (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)).const_mul I
  have hlim := (((h₀.sub h₁).add h₂).sub h₃)
  simp only [id, sechContour_rectangle ν hc, mul_zero, add_zero, sub_zero] at hlim
  rw [← sechContour_real]
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)).symm

end StationaryStates.Common
