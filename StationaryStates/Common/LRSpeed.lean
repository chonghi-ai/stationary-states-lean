import StationaryStates.Common.LRCluster

/-! A recursion on distance. Reducing the radius by R costs exp R.
The extra one makes the speed positive even for the zero interaction. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def propagationSpeed (d R : ℕ) (S : ℝ) : ℝ :=
  1 + 2*(2*(R:ℝ)+1)^d * S * Real.exp R

theorem propagationSpeed_pos (d R : ℕ) (S : ℝ) (hs : 0 ≤ S) :
    0 < propagationSpeed d R S := by
  unfold propagationSpeed
  positivity

def interactionBudget (d R i : ℕ) (S n : ℝ) : ℝ :=
  2 * Real.exp R * (2*(R:ℝ)+1)^d * (n*S) * Real.exp (-((i-R:ℕ):ℝ))

theorem interactionBudget_nonneg (d R i : ℕ) {S n : ℝ} (hs : 0 ≤ S) (hn : 0 ≤ n) :
    0 ≤ interactionBudget d R i S n := by
  unfold interactionBudget
  positivity

theorem nearDistance_bound {R i : ℕ} (hi : i ≤ R)
    {m n v : ℝ} (hm : 0 ≤ m) (hn : 1 ≤ n) (hv : 0 < v) (t : ℝ) :
    2*m ≤ 2 * Real.exp R * n * m * Real.exp (1 * (v*|t| - i)) := by
  have he : 1 ≤ Real.exp ((R:ℝ) + 1 * (v*|t| - i)) :=
    Real.one_le_exp_iff.mpr (by
      have hii : (i:ℝ) ≤ R := by exact_mod_cast hi
      linarith [mul_nonneg hv.le (abs_nonneg t)])
  calc
    _ ≤ 2*m*(n * Real.exp ((R:ℝ) + 1 * (v*|t| - i))) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hn he)
    _ = _ := by rw [Real.exp_add]; ring

theorem farDistance_bound (d R i : ℕ) (hi : R < i)
    {S m n : ℝ} (hs : 0 ≤ S) (hm : 0 ≤ m) (hn : 0 ≤ n) (t : ℝ) :
    let v := propagationSpeed d R S
    2*m*(interactionBudget d R i S n / v)*Real.exp (v*|t|) ≤
      2 * Real.exp R * n * m * Real.exp (1 * (v*|t| - i)) := by
  intro v
  have hv : 0 < v := propagationSpeed_pos d R S hs
  have hs' : 2*(2*(R:ℝ)+1)^d * S * Real.exp R / v ≤ 1 := by
    rw [div_le_iff₀ hv, one_mul]
    dsimp only [v, propagationSpeed]
    linarith
  refine le_trans (b := (2 * Real.exp R * n * m * Real.exp (1 * (v*|t| - i))) *
    (2*(2*(R:ℝ)+1)^d * S * Real.exp R / v)) ?_
    (mul_le_of_le_one_right (by positivity) hs')
  unfold interactionBudget
  rw [Nat.cast_sub hi.le, neg_sub, sub_eq_add_neg (R:ℝ), Real.exp_add, one_mul,
    sub_eq_add_neg (v * |t|), Real.exp_add]
  exact le_of_eq (by ring)

end StationaryStates.Common
