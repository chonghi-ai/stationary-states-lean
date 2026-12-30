import StationaryStates.Common.UcpLayerSize

/-! Dimension and energy estimates for the sites touched by the ball.
The Hilbert-Schmidt norm uses the density on the larger region W. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d q : ℕ} [NeZero q] (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    {Λ W : Finset (Fin d → ℤ)} {S c₁ : ℝ}

theorem layer_card (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (ℓ : ℕ) :
    (Λ \ (Λ \ latticeBall ℓ x)).card ≤ (2*ℓ+1)^d := by
  rw [← card_latticeBall ℓ x]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hz
  exact of_not_not fun h3 => h2 (Finset.mem_sdiff.mpr ⟨h1,h3⟩)

theorem layerY_ball (g : Λ ⊆ W) (x : Fin d → ℤ) (ℓ : ℕ) (hβ : 0 ≤ β)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hS : SiteStrength Φ S) (hS₀ : 0 ≤ S)
    (hc₁ : gibbsVolumeRate q β S + 1 ≤ c₁) (hσ : (hμ.density Λ).mat.PosDef) :
    let h : Λ \ latticeBall ℓ x ⊆ Λ := Finset.sdiff_subset
    let Y := layerY β Φ h (hμ.density Λ) ((2*(ℓ:ℝ)+1)^d*S)
    (regionEmbed g q Y).PosSemidef ∧
      hsNorm (regionEmbed g q Y * CFC.sqrt (hμ.density W).mat) ≤ layerM d ℓ c₁ := by
  intro h Y
  have hn := layer_card Λ x ℓ
  have hn' : ((Λ \ (Λ \ latticeBall ℓ x)).card : ℝ) ≤ (2*(ℓ:ℝ)+1)^d := by
    exact_mod_cast hn
  have hb := (layerEnergy_norm Φ h hS).trans (mul_le_mul_of_nonneg_right hn' hS₀)
  have hm := layerY_lift β Φ h (hμ.density Λ) _ g (hμ.density W) (hμ.density_restrict g)
    hΦ hσ hβ hb
  simp only [Config,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow] at hm
  exact ⟨lift_posSemidef g _ (layerY_positive β Φ h _ _ hΦ hσ hβ hb),
    hm.trans (layer_surprisal_bound hβ hS₀ hc₁ hn)⟩

end StationaryStates.Common
