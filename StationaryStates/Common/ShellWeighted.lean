import StationaryStates.Common.ShellPartition
import StationaryStates.Common.ShellCard

/-! A L919–921, L937 and B L1536, L1560–1562, with a finite outer cutoff. -/
namespace StationaryStates.Common

theorem far_weighted_sum (d N m H : ℕ) (hd : 1 ≤ d) (hmH : m ≤ H)
    (a : ℝ) (e : ℕ → ℝ) (f : (Fin d → ℤ) → ℝ)
    (ha : 0 ≤ a) (he : ∀ j, 0 ≤ e j) (hf : ∀ y, 0 ≤ f y)
    (hsite : ∀ j ∈ Finset.Ioc m H, ∀ y ∈ boxShell d N j, f y ≤ e j * a) :
    let S := ∑ y ∈ latticeBox d (N+H) \ latticeBox d (N+m), f y
    0 ≤ S ∧ S ≤
      (∑ j ∈ Finset.Ioc m H, 2 * (d : ℝ) * (2 * (N : ℝ) + 2 * j + 1)^(d-1) * e j) * a := by
  intro S
  refine ⟨Finset.sum_nonneg fun y _ => hf y, ?_⟩
  unfold S
  rw [sum_boxShell d N m H hmH f, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro j hj
  have hj1 : 1 ≤ j := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le m) (Finset.mem_Ioc.mp hj).1)
  have hc : ((boxShell d N j).card : ℝ) ≤
      2 * (d : ℝ) * (2 * (N : ℝ) + 2 * j + 1)^(d-1) := by
    exact_mod_cast card_boxShell_le d N j hd hj1
  refine (Finset.sum_le_card_nsmul _ f (e j * a) (hsite j hj)).trans ?_
  rw [nsmul_eq_mul, mul_assoc _ (e j) a]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (he j) ha)

end StationaryStates.Common
