import StationaryStates.Common.MeanRadius

/-! Boundary and enlarged volume estimates in every positive dimension. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

def meanVolumeCost := 3 + 3 * meanRadiusCost d R a

include ha in
theorem meanVolumeCost_pos : 0 < meanVolumeCost d R a := by
  have := meanRadiusCost_pos d R a ha
  unfold meanVolumeCost
  positivity

include ha in
theorem meanVolume_linear (i : ℕ) :
    meanSide (i + 3*meanRadius d R a i) + 2 ≤ meanVolumeCost d R a * meanSide i := by
  have h := meanRadius_linear d R a ha i
  have h1 := meanSide_ge_one i
  unfold meanVolumeCost meanSide at *
  push_cast
  linarith

theorem meanBoundary_coarse (i l : ℕ) :
    ((balanceBoundary d i l).card:ℝ) ≤ (meanSide (i+3*l)+2)^d := by
  have h : balanceBoundary d i l ⊆ latticeBox d (i+3*l) :=
    fun _ hx => latticeBox_mono (by omega) (Finset.mem_sdiff.mp hx).1
  have hc : ((balanceBoundary d i l).card:ℝ) ≤ (latticeBox d (i+3*l)).card :=
    by exact_mod_cast Finset.card_le_card h
  rw [meanSide_card] at hc
  exact hc.trans (pow_le_pow_left₀ (meanSide_pos _).le (by linarith) _)

include hd in
theorem meanBoundary_fine (i l : ℕ) :
    ((balanceBoundary d i l).card:ℝ) ≤
      4*(d:ℝ)*meanSide l * (meanSide (i+3*l)+2)^(d-1) := by
  have h := balanceBoundary_le d i l hd
  have hp : ((balanceBoundary d i l).card:ℝ) ≤
      4*(l:ℝ)*d*(2*(i:ℝ)+4*l+1)^(d-1) := by exact_mod_cast h
  refine hp.trans ?_
  rw [mul_right_comm 4 (l:ℝ)]
  unfold meanSide
  push_cast
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l]) _

include hd hc hcA in
theorem meanBoundary_raw (i l : ℕ) :
    cA * layerM d l c * (balanceBoundary d i l).card ≤
      (8*cA*c*d) * meanSide l^(d+1) * (meanSide (i+3*l)+2)^(d-1) := by
  refine (mul_le_mul_of_nonneg_left (meanBoundary_fine d hd i l)
    (show 0 ≤ cA * layerM d l c by unfold layerM; positivity)).trans_eq ?_
  change cA * (2*c*meanSide l^d) * _ = _
  rw [pow_succ]
  ring

end StationaryStates.Common
