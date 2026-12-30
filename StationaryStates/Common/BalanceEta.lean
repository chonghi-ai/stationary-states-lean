import StationaryStates.Common.BalanceEnvelope

/-! Estimate the complete error, including the volume of the next
collar. The initial constant c need not be positive. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (c : ℝ) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (C a : ℝ)
    (hC : 0 < C) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ C*(1+(j:ℝ))*Real.exp (-a*j))

def balanceEtaCost (R : ℕ) (c C a : ℝ) :=
  |c| * (16*(∑' j, balanceEnvelope C a j)) * Real.exp (3*a/4*R)

include hC in
theorem balanceEtaCost_nonneg : 0 ≤ balanceEtaCost R c C a :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
    (tsum_nonneg (balanceEnvelope_nonneg C a hC)))) (Real.exp_pos _).le

include he hC ha hex

theorem balanceEnvelope_boundary (i l : ℕ) :
    3*((balanceBoundary 1 i l).card:ℝ)*e (l+1) ≤
      12*(∑' j, balanceEnvelope C a j)*Real.exp (-(3*a/4)*(l-R:ℕ)) := by
  have hp := balanceEnvelope_point e C a hC ha hex (l-R) (l+1) (by omega)
  have hu := (balanceEnvelope_summable C a ha).le_tsum (l+1)
    (fun j _ => balanceEnvelope_nonneg C a hC j)
  rw [balanceBoundary_line]
  push_cast at hp ⊢
  linarith only [hp, he (l+1), mul_le_mul_of_nonneg_right hu
    (Real.exp_pos (-(3*a/4)*(l-R:ℕ))).le]

theorem balanceEta_line (i l N : ℕ) (hl : R ≤ l) :
    |balanceEta 1 R c e i l N| ≤
      balanceEtaCost R c C a * (latticeBox 1 N).card * Real.exp (-(3*a/4)*l) := by
  have hh : 0 ≤ ∑' j, shellTailTerm 1 N (l-R) e j := tsum_nonneg (shellTailTerm_nonneg 1 N (l-R) e he)
  let B := 2*(∑' j, shellTailTerm 1 N (l-R) e j) +
    3*((balanceBoundary 1 i l).card:ℝ)*e (l+1)
  have hb : 0 ≤ B := by
    unfold B
    have := he (l+1)
    positivity
  have hu : B ≤ 16*(∑' j, balanceEnvelope C a j)*Real.exp (-(3*a/4)*(l-R:ℕ)) := by
    unfold B
    linarith only [balanceEnvelope_shell e he C a hC ha hex (l-R) N,
      balanceEnvelope_boundary R e he C a hC ha hex i l]
  change |c * ((latticeBox 1 N).card:ℝ) * B| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hb, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [Nat.cast_sub hl, show -(3*a/4)*((l:ℝ)-R) = 3*a/4*R + -(3*a/4)*l by ring,
    Real.exp_add, balanceEtaCost]
  ring

end StationaryStates.Common
