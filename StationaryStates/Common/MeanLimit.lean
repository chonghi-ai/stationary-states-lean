import StationaryStates.Common.MeanBoundary
import StationaryStates.Common.MeanEtaBound

/-! A Proposition 7.5. A single explicit logarithmic scale makes the
coarse entropy cost per site tend to zero in every positive dimension. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

include hd hc hcA he hK ha hex

theorem meanCost_normalized (i : ℕ) :
    meanCost d R c cA e i (meanRadius d R a i) / (latticeBox d i).card ≤
      meanBoundaryCost d R c cA a / Real.sqrt (meanSide i) +
        meanEtaCost d R c K a / meanSide i := by
  rw [meanCost, add_div]
  exact add_le_add (meanBoundary_bound d R c cA hd hc hcA a ha i)
    (meanEta_bound d R c e hc he K a hK ha hex i)

theorem meanCost_log_limit :
    Tendsto (fun i => meanCost d R c cA e i (meanRadius d R a i) / (latticeBox d i).card)
      atTop (𝓝 0) := by
  have hb : Tendsto (fun i => meanBoundaryCost d R c cA a / Real.sqrt (meanSide i))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp meanSide_tendsto)
  have ht : Tendsto (fun i => meanEtaCost d R c K a / meanSide i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop meanSide_tendsto
  have hu := hb.add ht
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => div_nonneg (meanCost_nonneg d R c cA e hc hcA he i _) (Nat.cast_nonneg _))
    (meanCost_normalized d R c cA e hd hc hcA he K a hK ha hex)

theorem meanCost_limit :
    ∃ L : ℕ → ℕ, (∀ i, R ≤ L i) ∧
      Tendsto (fun i => meanCost d R c cA e i (L i) / (latticeBox d i).card) atTop (𝓝 0) :=
  ⟨meanRadius d R a, fun i => (Nat.le_succ R).trans (meanRadius_lower d R a i),
    meanCost_log_limit d R c cA e hd hc hcA he K a hK ha hex⟩

end StationaryStates.Common
