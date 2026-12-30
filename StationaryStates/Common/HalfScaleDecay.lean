import StationaryStates.Batch42

/-! A single positive coefficient for the jump and drift contributions at half radius. -/
noncomputable section
namespace StationaryStates.Common

def localityConstant (J W K L a : ℝ) : ℝ :=
  1 + (J * W + 2 * (2 * K * J + L)) * Real.exp a

theorem localityConstant_pos {J W K L a : ℝ}
    (hJ : 0 ≤ J) (hW : 0 ≤ W) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    0 < localityConstant J W K L a := by
  unfold localityConstant
  positivity

theorem halfScale_decay (d i : ℕ) {J W K L a : ℝ}
    (hJ : 0 ≤ J) (hW : 0 ≤ W) (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 < a) :
    let j : ℕ := i / 2
    J * Real.exp (-a * i) * W +
      2 * (2 * K * (J * Real.exp (-a * j)) +
        L * (1 + (i : ℝ)) ^ d * Real.exp (-a * j)) ≤
      localityConstant J W K L a * (1 + (i : ℝ)) ^ d * Real.exp (-(a / 2) * i) := by
  intro j
  have hij : (j : ℝ) ≤ i := by exact_mod_cast Nat.div_le_self i 2
  have hh : (i : ℝ) ≤ 2 * (j : ℝ) + 1 := by
    exact_mod_cast (show i ≤ 2 * j + 1 by unfold j; omega)
  have hhalf : Real.exp (-a * j) ≤ Real.exp a * Real.exp (-(a / 2) * i) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hh ha.le]
  have hfull : Real.exp (-a * i) ≤ Real.exp (-a * j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hij (neg_nonpos.mpr ha.le))
  have hpoly : 1 ≤ (1 + (i : ℝ)) ^ d :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hj : Real.exp (-a * j) ≤
      (1 + (i : ℝ)) ^ d * (Real.exp a * Real.exp (-(a / 2) * i)) :=
    hhalf.trans (le_mul_of_one_le_left (by positivity) hpoly)
  calc
    _ ≤ J * ((1 + (i : ℝ)) ^ d * (Real.exp a * Real.exp (-(a / 2) * i))) * W +
        2 * (2 * K *
          (J * ((1 + (i : ℝ)) ^ d * (Real.exp a * Real.exp (-(a / 2) * i)))) +
          L * (1 + (i : ℝ)) ^ d * (Real.exp a * Real.exp (-(a / 2) * i))) := by
      have hi := hfull.trans hj
      gcongr
    _ = ((J * W + 2 * (2 * K * J + L)) * Real.exp a) *
        (1 + (i : ℝ)) ^ d * Real.exp (-(a / 2) * i) := by ring
    _ ≤ _ := by
      unfold localityConstant
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (Real.exp_pos _).le

end StationaryStates.Common
