import StationaryStates.Common.PinskerTraces

/-! A compact parameter interval for the finite data-processing
inequality. The integrated kernel is the scalar Klein remainder. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def dpiLine (x y t : ℝ) := y + t*(x-y)

def dpiKernel (x y t : ℝ) := (x-y)^2/dpiLine x y t

theorem dpiLine_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < dpiLine x y t := by
  rcases le_total x y with h | h
  · exact hx.trans_le (by unfold dpiLine; nlinarith [ht.2])
  · exact hy.trans_le (le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr h)))

theorem dpiKernel_continuous {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ContinuousOn (dpiKernel x y) (Set.Icc 0 1) := by
  unfold dpiKernel
  exact continuousOn_const.div (by unfold dpiLine; fun_prop)
    (fun _ ht => (dpiLine_pos hx hy ht).ne')

theorem dpiKernel_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0:ℝ)..1, (1-t)*dpiKernel x y t) =
      x*(Real.log x - Real.log y)-x+y := by
  let F := fun t => x*Real.log (dpiLine x y t) - t*(x-y)
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt F ((1-t)*dpiKernel x y t) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hp := dpiLine_pos hx hy ht
    have hl : HasDerivAt (dpiLine x y) (x-y) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (x-y)).const_add y)
    have h := ((hl.log hp.ne').const_mul x).sub ((hasDerivAt_id' t).mul_const (x-y))
    convert h using 1
    unfold dpiKernel
    field_simp
    unfold dpiLine
    ring
  have hi : IntervalIntegrable (fun t => (1-t)*dpiKernel x y t) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).mul (dpiKernel_continuous hx hy)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [F, dpiLine, one_mul, zero_mul, add_zero, sub_zero, add_sub_cancel]
  ring

end StationaryStates.Common
