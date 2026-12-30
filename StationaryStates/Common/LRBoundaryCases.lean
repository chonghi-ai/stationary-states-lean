import StationaryStates.Common.FiniteRangeLR

/-! Empty support, coincident regions and arbitrary finite supports. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ}
theorem evolution_empty_support {Y : Finset (Fin d → ℤ)} (H : LocalObs Y q) (t : ℝ)
    (A : LocalObs (∅ : Finset (Fin d → ℤ)) q) :
    boxEvolution H t (regionEmbed (Finset.empty_subset Y) q A) =
      regionEmbed (Finset.empty_subset Y) q A := by
  have he := relativePhase_cancel H (-t)
  rw [neg_neg] at he
  rw [regionEmbed_empty, relativePhase_evolution, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, he]

theorem evolution_same_volume (D : Finset (Fin d → ℤ)) (H A : LocalObs D q) (t : ℝ) :
    boxEvolution H t A - boxEvolution (regionEmbed (Finset.Subset.refl D) q H) t A = 0 := by
  rw [regionEmbed_self, sub_self]

theorem finiteRange_evolution (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R)
    (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S) (ht : SiteStrength Φ S)
    {X D D' : Finset (Fin d → ℤ)} (hX : X ⊆ D) (h : D ⊆ D') (i : ℕ)
    (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) (t : ℝ) (A : LocalObs X q) :
    let B := regionEmbed (hX.trans h) q A
    ‖boxEvolution (boxHamiltonian D' q Φ) t B -
      boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t B‖ ≤
      2 * Real.exp R * (X.card:ℝ) * ‖A‖ * Real.exp (propagationSpeed d R S * |t| - i) := by
  rcases X.eq_empty_or_nonempty with he | hn
  · subst X
    dsimp only
    rw [evolution_empty_support, evolution_empty_support, sub_self, norm_zero]
    positivity
  · simpa only [one_mul] using finiteRange_LR Φ hΦ hq R hr hR S hs ht hn hX h i hz t A

end StationaryStates.Common
