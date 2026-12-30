import StationaryStates.Common.MeanScale

/-! The chosen logarithmic radius supplies a full extra inverse power
for the locality error and a square-root saving for the boundary. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

include ha

theorem meanRadius_exp (i : ℕ) :
    Real.exp (-(a/2)*(meanRadius d R a i:ℝ)) * meanSide i^(d+1) ≤ 1 := by
  have hl : 2*((d:ℝ)+1)/a*Real.log (meanSide i) ≤ (meanRadius d R a i:ℝ) :=
    (Nat.le_ceil _).trans (by unfold meanRadius; push_cast; linarith)
  have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ a/2 by positivity)
  rw [← mul_assoc, show a/2*(2*((d:ℝ)+1)/a) = (d:ℝ)+1 by field_simp] at h
  have hp : meanSide i^(d+1) = Real.exp (((d+1:ℕ):ℝ)*Real.log (meanSide i)) := by
    rw [Real.exp_nat_mul, Real.exp_log (meanSide_pos i)]
  rw [hp, ← Real.exp_add, Real.exp_le_one_iff, Nat.cast_succ]
  linarith

theorem meanRadius_rpow (i : ℕ) :
    meanSide (meanRadius d R a i) ≤
      meanRadiusCost d R a * meanSide i^(1/(2*((d:ℝ)+1))) := by
  let B := 2*((d:ℝ)+1)/a
  let q := 2*((d:ℝ)+1)
  let x := meanSide i
  have hB : 0 < B := by unfold B; positivity
  have hq : 0 < q := by unfold q; positivity
  have he : 0 < 1/q := by positivity
  have hh := Nat.ceil_lt_add_one (mul_nonneg hB.le (Real.log_nonneg (meanSide_ge_one i)))
  have ht := Real.log_le_rpow_div (meanSide_pos i).le he
  rw [div_div_eq_mul_div, div_one] at ht
  have hu := Real.one_le_rpow (meanSide_ge_one i) he.le
  change 2*((R+1+⌈B*Real.log x⌉₊:ℕ):ℝ)+1 ≤
    (2*((R:ℝ)+2+B*q)+1)*x^(1/q)
  push_cast
  unfold x
  linarith only [hh, mul_le_mul_of_nonneg_left ht hB.le,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*((R:ℝ)+2)+1 by positivity)]

theorem meanRadius_pow (i : ℕ) :
    meanSide (meanRadius d R a i)^(d+1) ≤
      meanRadiusCost d R a ^ (d+1) * Real.sqrt (meanSide i) := by
  have h := pow_le_pow_left₀ (meanSide_pos _).le (meanRadius_rpow d R a ha i) (d+1)
  rw [mul_pow, ← Real.rpow_mul_natCast (meanSide_pos i).le, Nat.cast_succ,
    show 1/(2*((d:ℝ)+1))*((d:ℝ)+1) = 1/2 by field_simp, ← Real.sqrt_eq_rpow] at h
  exact h

theorem meanRadius_linear (i : ℕ) :
    meanSide (meanRadius d R a i) ≤ meanRadiusCost d R a * meanSide i := by
  refine (meanRadius_rpow d R a ha i).trans (mul_le_mul_of_nonneg_left ?_
    (meanRadiusCost_pos d R a ha).le)
  exact (Real.rpow_le_rpow_of_exponent_le (meanSide_ge_one i) (show
    1/(2*((d:ℝ)+1)) ≤ 1 by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d])).trans_eq
    (Real.rpow_one _)

end StationaryStates.Common
