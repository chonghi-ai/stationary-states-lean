import StationaryStates.Common.UcpLayerLocality
import StationaryStates.Common.UcpLayerBall
import StationaryStates.Common.OrbitLayerLoss
import StationaryStates.Common.OrbitVolume

/-! Single-site layer estimate of B Lemma 6.4. No assumption of
stationarity is needed for this part of the proof. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    {e : ℕ → ℝ} {M S c₁ cB cA : ℝ}
    (hc : SystemCompatible T) (hb : SystemBound T M) (hs : SystemSupport T)
    (h1 : SystemKillsOne T) (hl : quasiSiteLocality T e) (he : ∀ j, 0 ≤ e j)
    (hβ : 0 ≤ β) (hΦ : ∀ Z, (Φ Z).IsHermitian) (h0 : Φ ∅ = 0)
    (hS : SiteStrength Φ S) (hS₀ : 0 ≤ S) (hc₁ : gibbsVolumeRate q β S + 1 ≤ c₁)
    (hB : 0 ≤ cB) (hA : 0 ≤ cA) (hsize : EntropySize β Φ hμ c₁)
    (hloss : FiniteLayerLoss T β Φ cB cA)

theorem layer_ball_inside {i ℓ n' : ℕ} {x : Fin d → ℤ}
    (hn : i + 3*ℓ ≤ n') (hx : x ∈ latticeBox d (i + 2*ℓ)) :
    latticeBall ℓ x ⊆ latticeBox d n' := by
  intro y hy
  have hi : ℓ + (i + 2*ℓ) ≤ n' := by omega
  apply (mem_latticeBall n' 0 y).mpr
  refine (dist_triangle y x 0).trans ((add_le_add ((mem_latticeBall ℓ x y).mp hy)
    ((mem_latticeBall (i + 2*ℓ) 0 x).mp hx)).trans ?_)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr hi

include hc hb hβ hΦ h0 hS hS₀ hc₁ hB hA hsize hloss in
theorem layer_finite_loss {Λ W : Finset (Fin d → ℤ)} (g : Λ ⊆ W) {x : Fin d → ℤ}
    (hx : x ∈ W) (ℓ : ℕ) :
    let h : Λ \ latticeBall ℓ x ⊆ Λ := Finset.sdiff_subset
    let Y := layerY β Φ h (hμ.density Λ) ((2*(ℓ:ℝ)+1)^d*S)
    let I := quasiInclusion d q
    let E := nestedEntropy T β Φ W (hμ.density W) x
    (-(μ (quasiSite I T W x (regionToAmbient I Λ Y))).re ≤
      min (cB * layerM d ℓ c₁ * Real.sqrt E) (cA * layerM d ℓ c₁)) := by
  intro h Y I E
  have hσ := (layerTest_size β Φ hμ h0 hS hsize Λ).1
  have hρ := (layerTest_size β Φ hμ h0 hS hsize W).1
  obtain ⟨hy,hu⟩ := layerY_ball β Φ hμ g x ℓ hβ hΦ hS hS₀ hc₁ hσ
  rw [layer_pairing T hμ hc hb hx g Y]
  exact (hloss W x hx _ hρ _ hy).trans (min_le_min
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hB) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hu hA))

include hc hb hs h1 hl he hβ hΦ h0 hS hS₀ hc₁ hB hA hsize hloss in
theorem layerBounds : LayerBounds T β Φ hμ e c₁ cB cA := by
  intro i ℓ n' hn x hx Λ W X E I
  let D := Λ \ latticeBall ℓ x
  let b := (2*(ℓ:ℝ)+1)^d*S
  have h : D ⊆ Λ := Finset.sdiff_subset
  have g : Λ ⊆ W := latticeBox_mono (by omega)
  have hw : latticeBall ℓ x ⊆ W := layer_ball_inside hn (Finset.mem_sdiff.mp hx).1
  have hx' : x ∈ W := hw (center_in_ball _ _)
  have hc' : 0 ≤ c₁ := (add_nonneg (gibbsVolumeRate_nonneg hβ hS₀) zero_le_one).trans hc₁
  have hd := (layerTest_size β Φ hμ h0 hS hsize D).1
  have hsplit := layer_ambient_split β Φ hμ h b hd
  obtain ⟨hz,hy⟩ := layer_oscillations β Φ hμ h b h0 hS hsize hc'
  have hf := (layer_far T hμ hc hb hs h1 hl (Λ := Λ) (ℓ := ℓ) (x := x)
    (layerTest β Φ (hμ.density D))).trans (mul_le_mul_of_nonneg_left hz (he _))
  have ho := (layer_outer T hμ hc hb h1 hl hx' hw _).trans
    (mul_le_mul_of_nonneg_left hy (he _))
  have hp := layer_finite_loss T β Φ hμ hc hb hβ hΦ h0 hS hS₀ hc₁ hB hA hsize hloss g hx' ℓ
  exact (layer_real_estimate μ _ _ _ _ _ (quasiSiteLocality_limit_one T hc hb h1 hl x)
    hsplit hf ho hp).trans_eq (by ring)

end StationaryStates.Common
