import StationaryStates.Common.MeanVolume

/-! The normalized layer contribution vanishes at least as fast as
the inverse square root of the side length. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

def meanBoundaryCost := (8*cA*c*d) * meanRadiusCost d R a^(d+1) *
  meanVolumeCost d R a^(d-1)

include hd hc hcA ha in
theorem meanBoundary_bound (i : ℕ) :
    let l := meanRadius d R a i
    cA * layerM d l c * (balanceBoundary d i l).card / (latticeBox d i).card ≤
      meanBoundaryCost d R c cA a / Real.sqrt (meanSide i) := by
  intro l
  have hp := meanSide_pos i
  have hr := meanRadiusCost_pos d R a ha
  have hu := meanSide_pos (i+3*l)
  have hv := meanSide_pos l
  have hs := meanVolume_linear d R a ha i
  have h1 := meanRadius_pow d R a ha i
  have h2 := pow_le_pow_left₀ (by positivity) hs (d-1)
  rw [meanSide_card]
  refine (div_le_div_of_nonneg_right (meanBoundary_raw d c cA hd hc hcA i l)
    (by positivity)).trans ?_
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 8*cA*c*d by positivity)) h2
    (by change 0 ≤ (meanSide (i+3*l)+2)^(d-1); positivity) (by positivity)
  refine (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_pow]
  have hx : meanSide i^d = meanSide i^(d-1) * Real.sqrt (meanSide i)^2 := by
    rw [Real.sq_sqrt hp.le, ← pow_succ, Nat.sub_add_cancel hd]
  rw [hx, meanBoundaryCost]
  ring

end StationaryStates.Common
