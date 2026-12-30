import StationaryStates.Common.OrbitRegionClosure

/-! Every lattice subset yields a closed star subalgebra. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {Y : Set (Fin d → ℤ)} {A B : QuasiLocal d q}

theorem regionLocal_common (ha : A ∈ regionLocalSet q Y) (hb : B ∈ regionLocalSet q Y) :
    ∃ D : Finset (Fin d → ℤ), (D : Set (Fin d → ℤ)) ⊆ Y ∧
      A ∈ Set.range (regionToAmbient (quasiInclusion d q) D) ∧
      B ∈ Set.range (regionToAmbient (quasiInclusion d q) D) := by
  obtain ⟨X,hX,U,hu⟩ := ha
  obtain ⟨W,hW,V,hv⟩ := hb
  have h : X ⊆ X ∪ W := Finset.subset_union_left
  have g : W ⊆ X ∪ W := Finset.subset_union_right
  refine ⟨X ∪ W,?_,⟨regionEmbed h q U,(regionToAmbient_comp _ quasiInclusion_comp h U).trans hu⟩,
    ⟨regionEmbed g q V,(regionToAmbient_comp _ quasiInclusion_comp g V).trans hv⟩⟩
  rw [Finset.coe_union]
  exact Set.union_subset hX hW

def regionLocalAlgebra (q : ℕ) [NeZero q] (Y : Set (Fin d → ℤ)) :
    StarSubalgebra ℂ (QuasiLocal d q) where
  carrier := regionLocalSet q Y
  add_mem' := by
    intro A B ha hb
    obtain ⟨D,hD,⟨U,hu⟩,⟨V,hv⟩⟩ := regionLocal_common ha hb
    exact ⟨D,hD,U+V,(map_add (regionToAmbient (quasiInclusion d q) D) U V).trans
      (congrArg₂ (· + ·) hu hv)⟩
  mul_mem' := by
    intro A B ha hb
    obtain ⟨D,hD,⟨U,hu⟩,⟨V,hv⟩⟩ := regionLocal_common ha hb
    exact ⟨D,hD,U*V,(map_mul (regionToAmbient (quasiInclusion d q) D) U V).trans
      (congrArg₂ (· * ·) hu hv)⟩
  algebraMap_mem' := fun z =>
    ⟨∅,by simp,algebraMap ℂ (LocalObs (∅ : Finset (Fin d → ℤ)) q) z,
      (regionToAmbient (quasiInclusion d q) ∅).toAlgHom.commutes z⟩
  star_mem' := by
    rintro _ ⟨D,hD,U,hu⟩
    exact ⟨D,hD,star U,(map_star (regionToAmbient (quasiInclusion d q) D) U).trans
      (congrArg star hu)⟩

theorem quasiRegion_algebra (q : ℕ) [NeZero q] (Y : Set (Fin d → ℤ)) :
    ((regionLocalAlgebra q Y).topologicalClosure : Set (QuasiLocal d q)) = quasiRegion q Y :=
  rfl

theorem quasiRegion_closed (q : ℕ) [NeZero q] (Y : Set (Fin d → ℤ)) :
    IsClosed (quasiRegion q Y) := isClosed_closure

end StationaryStates.Common
