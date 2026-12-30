import StationaryStates.Common.Boxes

/-!
# The finite-region inclusions used in A §2.1 and B §2.1

The sites need no order or geometry. The complement below is relative to
the larger finite region. Matrix entries refer to the actual configurations.
-/
noncomputable section

namespace StationaryStates.Common

open Matrix
open scoped Classical Kronecker

variable {S : Type} [DecidableEq S] {X Y Z : Finset S} {q : ℕ}

/-- Restriction along the actual inclusion of sites. -/
def restrictCfg (h : X ⊆ Y) (σ : Config Y q) : Config X q :=
  fun x => σ ⟨x.val, h x.property⟩

/-- Two configurations coincide at every site outside X in their common region. -/
def AgreeOff (X : Finset S) (σ τ : Config Y q) : Prop :=
  ∀ i : ↥Y, i.val ∉ X → σ i = τ i

/-- Split the spin coordinates, without choosing an enumeration of either region. -/
def splitCfg (h : X ⊆ Y) (q : ℕ) : Config Y q ≃ Config X q × Config (Y \ X) q where
  toFun σ := (restrictCfg h σ, restrictCfg Finset.sdiff_subset σ)
  invFun p i := if hi : i.val ∈ X then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
  left_inv σ := by
    funext i
    dsimp [restrictCfg]
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp [restrictCfg]
      rw [dif_pos i.property]
    · funext i
      dsimp [restrictCfg]
      rw [dif_neg (Finset.mem_sdiff.mp i.property).2]

/-- Extension by the identity, transported back to the configuration basis of Y. -/
def regionEmbed (h : X ⊆ Y) (q : ℕ) : LocalObs X q →⋆ₐ[ℂ] LocalObs Y q :=
  StarAlgHom.comp (fromCoords (splitCfg h q))
    (leftEmbed (Config X q) (Config (Y \ X) q))

theorem regionEmbed_injective (h : X ⊆ Y) (q : ℕ) [NeZero q] :
    Function.Injective (regionEmbed h q) :=
  (fromCoords (splitCfg h q)).injective.comp (leftEmbed_injective _ _)

/-- Entry test for the identity on the untouched coordinates. -/
theorem restrictCfg_eq_iff (X : Finset S) (σ τ : Config Y q) :
    restrictCfg (show Y \ X ⊆ Y from Finset.sdiff_subset) σ =
    restrictCfg (show Y \ X ⊆ Y from Finset.sdiff_subset) τ ↔ AgreeOff X σ τ := by
  constructor
  · intro e i hi
    exact congrFun e ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
  · intro e
    funext i
    exact e ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩ (Finset.mem_sdiff.mp i.property).2

theorem regionEmbed_apply (h : X ⊆ Y) (A : LocalObs X q) (σ τ : Config Y q) :
    regionEmbed h q A σ τ =
      if AgreeOff X σ τ then A (restrictCfg h σ) (restrictCfg h τ) else 0 := by
  change A (restrictCfg h σ) (restrictCfg h τ) *
    (1 : LocalObs (Y \ X) q) (restrictCfg Finset.sdiff_subset σ)
      (restrictCfg Finset.sdiff_subset τ) = _
  rw [Matrix.one_apply]
  by_cases ha : AgreeOff X σ τ
  · rw [if_pos ((restrictCfg_eq_iff X σ τ).mpr ha), if_pos ha, mul_one]
  · rw [if_neg (mt (restrictCfg_eq_iff X σ τ).mp ha), if_neg ha, mul_zero]

theorem regionEmbed_self (X : Finset S) (A : LocalObs X q) :
    regionEmbed (show X ⊆ X from Finset.Subset.refl X) q A = A := by
  ext σ τ
  rw [regionEmbed_apply, if_pos (show AgreeOff X σ τ from fun i hi => (hi i.property).elim)]
  rfl

/-- The two complementary constraints partition Z ∖ X. -/
theorem agreeOff_trans_iff (h : X ⊆ Y) (g : Y ⊆ Z) (σ τ : Config Z q) :
    AgreeOff X σ τ ↔ AgreeOff Y σ τ ∧ AgreeOff X (restrictCfg g σ) (restrictCfg g τ) := by
  constructor
  · intro e
    exact ⟨fun i hi => e i (fun hx => hi (h hx)), fun j hj => e ⟨j.val, g j.property⟩ hj⟩
  · rintro ⟨ho, hi⟩ i hx
    by_cases hy : i.val ∈ Y
    · exact hi ⟨i.val, hy⟩ hx
    · exact ho i hy

/-- Compatibility on triples of nested finite regions, on every observable. -/
theorem regionEmbed_trans (h : X ⊆ Y) (g : Y ⊆ Z) (A : LocalObs X q) :
    regionEmbed g q (regionEmbed h q A) = regionEmbed (h.trans g) q A := by
  ext σ τ
  rw [regionEmbed_apply, regionEmbed_apply, regionEmbed_apply,
    agreeOff_trans_iff h g σ τ]
  by_cases hy : AgreeOff Y σ τ
  · rw [if_pos hy, and_iff_right hy]
    rfl
  · rw [if_neg hy, if_neg (fun p => hy p.1)]

end StationaryStates.Common
