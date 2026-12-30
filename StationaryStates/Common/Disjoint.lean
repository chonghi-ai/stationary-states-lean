import StationaryStates.Common.Regions

/-!
# Disjoint finite regions

Use the same coordinate split for both observables. The support of the
second observable need only be contained in the complementary region.
-/

noncomputable section

namespace StationaryStates.Common

open scoped Classical

variable {S : Type} [DecidableEq S] {X Y Z : Finset S} {q : ℕ}

/-- Extending from the complement gives the second tensor factor in the
coordinate system whose first factor is indexed by X. -/
theorem regionEmbed_sdiff (h : X ⊆ Z) (B : LocalObs (Z \ X) q) :
    regionEmbed (show Z \ X ⊆ Z from Finset.sdiff_subset) q B =
      fromCoords (splitCfg h q) (rightEmbed (Config X q) (Config (Z \ X) q) B) := by
  apply Matrix.ext
  intro σ τ
  have he : AgreeOff (Z \ X) σ τ ↔ restrictCfg h σ = restrictCfg h τ := by
    constructor
    · intro ha
      funext i
      exact ha ⟨i.val, h i.property⟩ (fun hm => (Finset.mem_sdiff.mp hm).2 i.property)
    · intro heq i hn
      have hi : i.val ∈ X := by
        by_contra hx
        exact hn (Finset.mem_sdiff.mpr ⟨i.property, hx⟩)
      exact congrFun heq ⟨i.val, hi⟩
  rw [regionEmbed_apply]
  let hc : Z \ X ⊆ Z := Finset.sdiff_subset
  change _ = (1 : Obs (Config X q)) (restrictCfg h σ) (restrictCfg h τ) *
    B (restrictCfg hc σ) (restrictCfg hc τ)
  simp only [Matrix.one_apply, he, ite_mul, one_mul, zero_mul]

/-- Observables supported on disjoint finite regions commute in every common
finite volume, even if the two supports do not exhaust it. -/
theorem regionEmbed_commute (h : X ⊆ Z) (g : Y ⊆ Z) (hd : Disjoint X Y)
    (A : LocalObs X q) (B : LocalObs Y q) :
    Commute (regionEmbed h q A) (regionEmbed g q B) := by
  have hy : Y ⊆ Z \ X := fun _ hj =>
    Finset.mem_sdiff.mpr ⟨g hj, fun hx => Finset.disjoint_left.mp hd hx hj⟩
  have hb : regionEmbed g q B =
      regionEmbed (show Z \ X ⊆ Z from Finset.sdiff_subset) q (regionEmbed hy q B) :=
    (regionEmbed_trans hy Finset.sdiff_subset B).symm
  rw [hb, regionEmbed_sdiff h]
  exact (left_right_commute (Config X q) (Config (Z \ X) q) A
    (regionEmbed hy q B)).map (fromCoords (splitCfg h q))

end StationaryStates.Common
