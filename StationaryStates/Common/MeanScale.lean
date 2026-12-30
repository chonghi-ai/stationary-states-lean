import StationaryStates.Common.UcpLayerStatement
import StationaryStates.Common.BalanceSizes

/-! A Proposition 7.5. The coarse cost from the layer estimate and
the error in the box enlarged by three collars. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

def meanCost (i l : ℕ) := cA * layerM d l c * (balanceBoundary d i l).card +
  balanceEta d R c e i l (i+3*l)

def meanSide (i : ℕ) := 2*(i:ℝ)+1

theorem meanSide_ge_one (i : ℕ) : 1 ≤ meanSide i := by
  unfold meanSide
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem meanSide_pos (i : ℕ) : 0 < meanSide i := zero_lt_one.trans_le (meanSide_ge_one i)

theorem meanSide_card (i : ℕ) : ((latticeBox d i).card:ℝ) = meanSide i^d := by
  rw [latticeBox, card_latticeBall]
  unfold meanSide
  push_cast
  rfl

theorem meanSide_tendsto : Tendsto meanSide atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  unfold meanSide
  linarith [Nat.cast_nonneg (α := ℝ) i]

def meanRadius (i : ℕ) := R+1+⌈(2*((d:ℝ)+1)/a)*Real.log (meanSide i)⌉₊

def meanRadiusCost := 2*((R:ℝ)+2+(2*((d:ℝ)+1)/a)*(2*((d:ℝ)+1)))+1

theorem meanRadius_lower (i : ℕ) : R+1 ≤ meanRadius d R a i := Nat.le_add_right _ _

include ha in
theorem meanRadiusCost_pos : 0 < meanRadiusCost d R a := by
  unfold meanRadiusCost
  positivity

include hc hcA he in
theorem meanCost_nonneg (i l : ℕ) : 0 ≤ meanCost d R c cA e i l := by
  have hp := he (l+1)
  have ht : 0 ≤ ∑' j, shellTailTerm d (i+3*l) (l-R) e j :=
    tsum_nonneg (shellTailTerm_nonneg d (i+3*l) (l-R) e he)
  unfold meanCost layerM balanceEta
  positivity

end StationaryStates.Common
