import StationaryStates.Common.BalanceHarmonic

/-! B §6. A constant scale for interactions with an exact cutoff, in
dimensions one and two. The extra unit only affects the case R = 0. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

theorem balance_constant_diverges (d l i : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 2) (hl : 1 ≤ l) :
    ¬ Summable (fun k => (scaleWeights d (fun _ => l) i k)⁻¹) := by
  let C := 4*l*d*(2*i+4*l+1)
  apply balance_reciprocal_diverges _ (fun _ => balanceWeight_pos d _ l hd hl)
    ((C:ℝ)*(2*(l:ℝ)+1)^(2*d))
  intro k
  have hh : ((balanceBoundary d (balanceIndex (fun _ => l) i k) l).card : ℝ) ≤
      (C:ℝ) * ((k:ℝ)+1) := by exact_mod_cast balanceBoundary_constant d i l k hd hd'
  rw [mul_right_comm (C:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem scaleCriterion_constant (d R l : ℕ) (c : ℝ) (e : ℕ → ℝ)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (hl : 1 ≤ l) (hr : 2*R ≤ l)
    (he : ∀ j, R < j → e j = 0) :
    ScaleCriterion d R c e (fun _ => l) := by
  have hz (i) : scaleErrors d R c e (fun _ => l) i = 0 := by
    funext k
    exact balanceEta_zero d R c e _ l _ hr he
  refine ⟨monotone_const, fun _ => (show R ≤ l by omega), fun i =>
    balance_constant_diverges d l i hd hd' hl, ?_, ?_⟩
  · intro i
    rw [hz]
    exact summable_zero
  · simp only [hz, Pi.zero_apply, tsum_zero]
    exact tendsto_const_nhds

theorem scaleCriterion_commuting (d R : ℕ) (c : ℝ) (e : ℕ → ℝ)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (he : ∀ j, R < j → e j = 0) :
    ∃ L, ScaleCriterion d R c e L :=
  ⟨fun _ => max 1 (2*R), scaleCriterion_constant d R _ c e hd hd' (le_max_left _ _)
    (le_max_right _ _) he⟩

end StationaryStates.Common
