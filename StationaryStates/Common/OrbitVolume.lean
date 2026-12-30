import StationaryStates.Common.OrbitGibbsMarginal
import StationaryStates.Common.OrbitLogWindow

/-! Volume constants for the two regularizations. The interaction may
be summed over any subset of the powerset, with no repetitions. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def gibbsVolumeRate (q : ℕ) (β S : ℝ) := Real.log q + 2*β*S

theorem gibbsVolumeRate_nonneg {q : ℕ} [NeZero q] {β S : ℝ}
    (hβ : 0 ≤ β) (hS : 0 ≤ S) : 0 ≤ gibbsVolumeRate q β S := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  exact add_nonneg (Real.log_nonneg hq) (by positivity)

theorem gibbsLowerWeight_log {q : ℕ} [NeZero q] (n : ℕ) (β S : ℝ) :
    -Real.log (gibbsLowerWeight q n β S) = gibbsVolumeRate q β S * n := by
  have hq := NeZero.pos q
  rw [gibbsLowerWeight,Real.log_mul (by positivity) (by positivity),Real.log_inv,
    Real.log_pow,Real.log_exp,gibbsVolumeRate]
  ring

theorem gibbsLowerWeight_half_log {q n : ℕ} [NeZero q] (β S : ℝ) (hn : 1 ≤ n) :
    -Real.log (gibbsLowerWeight q n β S / 2) ≤ (gibbsVolumeRate q β S + 1) * n := by
  rw [Real.log_div (gibbsLowerWeight_pos _ _ _).ne' (by norm_num), neg_sub,
    sub_eq_add_neg, gibbsLowerWeight_log, add_mul,one_mul,add_comm]
  exact add_le_add le_rfl ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)).trans
    (by norm_num; exact_mod_cast hn))

variable {d q : ℕ} [NeZero q] (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)

theorem interaction_subsum_norm {S : ℝ} (hS : SiteStrength Φ S) (h0 : Φ ∅ = 0)
    (X : Finset (Fin d → ℤ)) (D : Finset (Finset (Fin d → ℤ))) (hD : D ⊆ X.powerset) :
    ‖∑ Z ∈ D, ambientInteraction Φ X Z‖ ≤ (X.card : ℝ)*S := by
  classical
  have he : (∑ Z ∈ D, ambientInteraction Φ X Z) =
      ∑ Z ∈ D ∩ activeTerms Φ X X, ambientInteraction Φ X Z := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro Z hZ hn
    have hz := Finset.mem_powerset.mp (hD hZ)
    rw [ambientInteraction,dif_pos hz]
    by_cases h : Φ Z = 0
    · rw [h,map_zero]
    obtain ⟨z,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (show Z ≠ ∅ by rintro rfl; contradiction)
    exact (hn (Finset.mem_inter.mpr ⟨hZ,(mem_activeTerms Φ).mpr
      ⟨hz,h,z,Finset.mem_inter.mpr ⟨hz hm, hm⟩⟩⟩)).elim
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    Finset.inter_subset_right (fun _ _ _ => norm_nonneg _)).trans ?_)
  refine (Finset.sum_le_sum ?_).trans (activeTerms_sum Φ hS X X)
  intro Z hZ
  rw [ambientInteraction,dif_pos ((mem_activeTerms Φ).mp hZ).1,regionEmbed_norm _ (NeZero.pos q)]

end StationaryStates.Common
