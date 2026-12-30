import StationaryStates.Common.UcpLayerSize

/-! A real scalar drops out of the oscillation of the layer. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem layer_oscillation {E : Type} [CStarAlgebra E] (X Y Z : E) (t : ℝ)
    (h : X = -Y + Z + t • (1 : E)) :
    realOscillation Y ≤ realOscillation Z + realOscillation X := by
  obtain ⟨a,ha,_⟩ := realOscillation_min X
  obtain ⟨b,hb,_⟩ := realOscillation_min Z
  obtain ⟨_,_,hl⟩ := realOscillation_min Y
  refine (hl (b+t-a)).trans ?_
  rw [show Y - (b+t-a) • (1 : E) = (Z - b • (1:E)) - (X - a • (1:E))
    by rw [h,sub_smul,add_smul]; abel]
  exact (norm_sub_le _ _).trans_eq (by rw [ha,hb])

variable {d q : ℕ} [NeZero q] (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    {D Λ : Finset (Fin d → ℤ)} {S c₁ : ℝ}

theorem layer_ambient_oscillation (D : Finset (Fin d → ℤ)) (X : LocalObs D q) :
    letI : CStarAlgebra (LocalObs D q) := {}
    realOscillation (regionToAmbient (quasiInclusion d q) D X) ≤ realOscillation X := by
  letI : CStarAlgebra (LocalObs D q) := {}
  let I := quasiInclusion d q
  obtain ⟨a,ha,_⟩ := realOscillation_min X
  obtain ⟨_,_,hl⟩ := realOscillation_min (regionToAmbient I D X)
  refine (hl a).trans_eq ?_
  rw [← ha,← regionToAmbient_norm I quasiInclusion_norm (NeZero.pos q) D (X - _),map_sub,
    ← Complex.coe_smul,← Complex.coe_smul,map_smul,map_one]

theorem layer_ambient_split (h : D ⊆ Λ) (b : ℝ)
    (hd : (hμ.density D).mat.PosDef) :
    let I := quasiInclusion d q
    let X := regionToAmbient I Λ (layerTest β Φ (hμ.density Λ))
    let Y := regionToAmbient I Λ (layerY β Φ h (hμ.density Λ) b)
    let Z := regionToAmbient I D (layerTest β Φ (hμ.density D))
    X = -Y + Z + (Real.log (Fintype.card (Config (Λ \ D) q)) + β*b) • (1 : QuasiLocal d q) := by
  have hd' : (restrictState h (hμ.density Λ)).mat.PosDef := by rw [hμ.density_restrict]; exact hd
  have ht := layerTest_split β Φ h (hμ.density Λ) b hd'
  rw [hμ.density_restrict] at ht
  dsimp only
  rw [ht,map_add,map_add,map_neg,regionToAmbient_comp _ quasiInclusion_comp,
    ← Complex.coe_smul, map_smul,map_one,Complex.coe_smul]

theorem layer_oscillations (h : D ⊆ Λ) (b : ℝ) (h0 : Φ ∅ = 0) (hS : SiteStrength Φ S)
    (hsize : EntropySize β Φ hμ c₁) (hc₁ : 0 ≤ c₁) :
    let I := quasiInclusion d q
    let Y := regionToAmbient I Λ (layerY β Φ h (hμ.density Λ) b)
    let Z := regionToAmbient I D (layerTest β Φ (hμ.density D))
    realOscillation Z ≤ c₁ * Λ.card ∧ realOscillation Y ≤ 2*c₁ * Λ.card := by
  intro I Y Z
  obtain ⟨hd,hz⟩ := layerTest_size β Φ hμ h0 hS hsize D
  have hz' : realOscillation Z ≤ c₁ * Λ.card :=
    (layer_ambient_oscillation _ _).trans (hz.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card h)) hc₁))
  have hx := (layer_ambient_oscillation _ _).trans (layerTest_size β Φ hμ h0 hS hsize Λ).2
  refine ⟨hz',(layer_oscillation _ Y Z _ (layer_ambient_split β Φ hμ h b hd)).trans ?_⟩
  exact (add_le_add hz' hx).trans_eq (by ring)

end StationaryStates.Common
