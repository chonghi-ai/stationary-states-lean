import StationaryStates.Common.BalanceTelescoping
import StationaryStates.Common.BalanceError

/-! B §6. The exponential locality profile satisfies the scale
criterion with the stated ceiling of the natural logarithm. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (c : ℝ) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (C a : ℝ)
    (hC : 0 < C) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ C*(1+(j:ℝ))*Real.exp (-a*j))

include he hC ha hex

theorem balanceLine_tail (i : ℕ) :
    Summable (scaleErrors 1 R c e (balanceLogRadius R a) i) ∧
    |∑' k, scaleErrors 1 R c e (balanceLogRadius R a) i k| ≤
      balanceLineCost R c C a / ((i:ℝ)+1) :=
  balanceTail_control _ _ (balanceLineCost_nonneg R c C a hC) i
    (balanceError_square R c e he C a hC ha hex i)

theorem balanceLine_tail_zero :
    Tendsto (fun i => ∑' k, scaleErrors 1 R c e (balanceLogRadius R a) i k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (balanceTail_tendsto (balanceLineCost R c C a)) (fun _ => norm_nonneg _)
    (fun i => by rw [Real.norm_eq_abs]; exact (balanceLine_tail R c e he C a hC ha hex i).2)

theorem scaleCriterion_log :
    ScaleCriterion 1 R c e (balanceLogRadius R a) :=
  ⟨balanceLogRadius_mono R a ha,
    fun i => (Nat.le_succ _).trans (balanceLogRadius_lower R a i),
    balance_line_diverges R a ha,
    fun i => (balanceLine_tail R c e he C a hC ha hex i).1,
    balanceLine_tail_zero R c e he C a hC ha hex⟩

theorem scaleCriterion_line : ∃ L, ScaleCriterion 1 R c e L :=
  ⟨_, scaleCriterion_log R c e he C a hC ha hex⟩

end StationaryStates.Common
