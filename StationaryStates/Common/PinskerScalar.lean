import StationaryStates.Common.OrbitRelative

/-! The pointwise Klein remainder with the asymmetric weight x + 2y.
Its second derivative after subtracting the rational bound is a
nonnegative multiple of (x - y)². -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def pinskerSlope (y x : ℝ) := 2*(Real.log x - Real.log y) - 3 + 27*y^2/(x+2*y)^2

def pinskerRemainder (y x : ℝ) :=
  2 * (x * (Real.log x - Real.log y) - x + y) - (3*x - 12*y + 27*y^2/(x+2*y))

theorem pinskerSlope_deriv {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (pinskerSlope y) (2*(x-y)^2*(x+8*y)/(x*(x+2*y)^3)) x := by
  have h : 0 < x+2*y := by positivity
  have H := ((((Real.hasDerivAt_log hx.ne').sub_const (Real.log y)).const_mul 2).sub_const 3).add
    ((hasDerivAt_const x (27*y^2)).div (((hasDerivAt_id' x).add_const (2*y)).pow 2)
      (pow_ne_zero 2 h.ne'))
  convert H using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem pinskerRemainder_deriv {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (pinskerRemainder y) (pinskerSlope y x) x := by
  have h : 0 < x+2*y := by positivity
  have H := (((((hasDerivAt_id' x).mul ((Real.hasDerivAt_log hx.ne').sub_const
    (Real.log y))).sub (hasDerivAt_id' x)).add_const y).const_mul 2).sub
    ((((hasDerivAt_id' x).const_mul 3).sub_const (12*y)).add
      ((hasDerivAt_const x (27*y^2)).div ((hasDerivAt_id' x).add_const (2*y)) h.ne'))
  convert H using 1
  unfold pinskerSlope
  field_simp
  ring

theorem pinskerSlope_mono {y : ℝ} (hy : 0 < y) : MonotoneOn (pinskerSlope y) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (pinskerSlope_deriv hy hx).continuousAt.continuousWithinAt)
    (f' := fun x => 2*(x-y)^2*(x+8*y)/(x*(x+2*y)^3))
    (fun x hx => (pinskerSlope_deriv hy (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx' : 0 < x := interior_subset hx
  positivity

theorem pinskerRemainder_nonneg {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    0 ≤ pinskerRemainder y x := by
  have h0 : pinskerSlope y y = 0 := by
    unfold pinskerSlope
    field_simp
    ring
  have h1 : pinskerRemainder y y = 0 := by
    unfold pinskerRemainder
    field_simp
    ring
  rw [← h1]
  rcases le_total y x with h | h
  · have hm : MonotoneOn (pinskerRemainder y) (Set.Ici y) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun z hz => (pinskerRemainder_deriv hy (hy.trans_le hz)).continuousAt.continuousWithinAt)
        (f' := pinskerSlope y) (fun z hz =>
          (pinskerRemainder_deriv hy (hy.trans_le (interior_subset hz))).hasDerivWithinAt) ?_
      intro z hz
      have h' : y ≤ z := interior_subset hz
      exact h0 ▸ pinskerSlope_mono hy hy (hy.trans_le h') h'
    exact hm Set.self_mem_Ici h h
  · have hm : AntitoneOn (pinskerRemainder y) (Set.Ioc 0 y) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
        (fun z hz => (pinskerRemainder_deriv hy hz.1).continuousAt.continuousWithinAt)
        (f' := pinskerSlope y) (fun z hz =>
          (pinskerRemainder_deriv hy (interior_subset hz).1).hasDerivWithinAt) ?_
      intro z hz
      obtain ⟨hz1, hz2⟩ := interior_subset hz
      exact h0 ▸ pinskerSlope_mono hy hz1 hy hz2
    exact hm ⟨hx,h⟩ ⟨hy, le_rfl⟩ h

theorem pinsker_scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3*(x-y)^2 ≤ 2 * (x+2*y) * (x * (Real.log x - Real.log y) - x + y) := by
  have h : 0 < x+2*y := by positivity
  have he : (x+2*y)*pinskerRemainder y x =
      2 * (x+2*y) * (x * (Real.log x - Real.log y) - x + y) - 3*(x-y)^2 := by
    unfold pinskerRemainder
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg h.le (pinskerRemainder_nonneg hy hx))

end StationaryStates.Common
