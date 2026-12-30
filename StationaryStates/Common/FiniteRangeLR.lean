import StationaryStates.Common.LRRecursion
import StationaryStates.Common.RelativeFlowBound

/-! A direct finite-volume proof of (LR′) by induction on the distance lower
bound. The supports need not be boxes. The interaction need not commute. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R)
    (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S) (ht : SiteStrength Φ S)
include hΦ hq hr hR hs ht

theorem finiteRange_distance {D D' : Finset (Fin d → ℤ)} (h : D ⊆ D') (i : ℕ) :
    lrAtDistance Φ h R S i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro X hn hX hz t A B
    let H' := boxHamiltonian D' q Φ
    let H := regionEmbed h q (boxHamiltonian D q Φ)
    have hh' : H'.IsHermitian := boxHamiltonian_hermitian D' q Φ hΦ
    have hh : H.IsHermitian := regionEmbed_hermitian h q _ (boxHamiltonian_hermitian D q Φ hΦ)
    have he : ‖B‖ = ‖A‖ := regionEmbed_norm (hX.trans h) hq A
    have hv := propagationSpeed_pos d R S hs
    rcases le_or_gt i R with hi | hi
    · have hn' : 1 ≤ (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
      refine (norm_sub_le (boxEvolution H' t B) (boxEvolution H t B)).trans ?_
      rw [boxEvolution_norm H' hh', boxEvolution_norm H hh, he, ← two_mul]
      exact nearDistance_bound hi (norm_nonneg A) hn' hv t
    · let P := ∑ Z ∈ activeTerms Φ X D, ambientInteraction Φ D' Z
      have hc' : Commute (H' - P) B := by
        have hc := activeTerms_commute_self Φ (hX.trans h) A
        rw [activeTerms_eq_of_far Φ hr h hi hz] at hc
        exact hc
      have hc : Commute (H - P) B := activeTerms_commute Φ h (hX.trans h) A
      have hp : P.IsHermitian := activeTerms_hermitian Φ hΦ X D D'
      have dh := active_difference Φ h R S hr ht hi (ih (i-R) (by omega)) hz
      refine (relative_flow_bound H' H P B hh' hh hp hc' hc _ _
        (interactionBudget_nonneg d R i hs (Nat.cast_nonneg X.card)) hv dh t).trans ?_
      rw [he]
      exact farDistance_bound d R i hi hs (norm_nonneg A) (Nat.cast_nonneg X.card) t

theorem finiteRange_LR :
    FiniteLR Φ (2 * Real.exp R) 1 (propagationSpeed d R S) := by
  intro X D D' hn hX h i hz t A
  exact finiteRange_distance Φ hΦ hq R hr hR S hs ht h i hn hX hz t A

end StationaryStates.Common
