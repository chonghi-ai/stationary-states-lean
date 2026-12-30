import StationaryStates.Common.BalanceEta

/-! Decay at the logarithmic scales. The constant is independent of
both the starting volume and the iteration index. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (c : ℝ) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (C a : ℝ)
    (hC : 0 < C) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ C*(1+(j:ℝ))*Real.exp (-a*j))

def balanceLineCost (R : ℕ) (c C a : ℝ) :=
  balanceEtaCost R c C a * (2*(1 + 2*balanceLogCost R a)^2)

include hC in
theorem balanceLineCost_nonneg : 0 ≤ balanceLineCost R c C a :=
  mul_nonneg (balanceEtaCost_nonneg R c C a hC) (by positivity)

include he hC ha hex

theorem balanceError_index (i k : ℕ) :
    let L := balanceLogRadius R a
    let n := balanceIndex L i k
    |scaleErrors 1 R c e L i k| ≤ balanceLineCost R c C a / ((n:ℝ)+2)^2 := by
  intro L n
  let s := n+2*L n
  have hp := balanceEtaCost_nonneg R c C a hC
  have hexp := balanceLogRadius_exp R a ha n
  have hl : R ≤ L n := (Nat.le_succ _).trans (balanceLogRadius_lower R a n)
  unfold scaleErrors
  rw [balanceIndex_succ]
  refine (balanceEta_line R c e he C a hC ha hex n (L n) (s+L s) hl).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (balance_volume_step R a ha n) hp) (Real.exp_pos _).le).trans ?_
  apply (le_div_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hexp (balanceLineCost_nonneg R c C a hC)
  rw [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  unfold balanceLineCost L
  ring

theorem balanceError_square (i k : ℕ) :
    |scaleErrors 1 R c e (balanceLogRadius R a) i k| ≤
      balanceLineCost R c C a / (((k+i:ℕ):ℝ)+2)^2 := by
  have hl : ∀ n, 1 ≤ balanceLogRadius R a n :=
    fun n => (show 1 ≤ R+1 by omega).trans (balanceLogRadius_lower R a n)
  have hk : k+i ≤ balanceIndex (balanceLogRadius R a) i k :=
    (by omega : k+i ≤ i+2*k).trans (balanceIndex_lower _ hl i k)
  refine (balanceError_index R c e he C a hC ha hex i k).trans ?_
  exact div_le_div_of_nonneg_left (balanceLineCost_nonneg R c C a hC)
    (by positivity) (by gcongr)

end StationaryStates.Common
