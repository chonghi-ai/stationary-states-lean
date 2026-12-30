import StationaryStates.Common.UcpPropagationQuasi

/-! A §2.1. The support may be an arbitrary subset of the lattice.
The corresponding observables form the closure of the union of the
local algebras of its finite subregions. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]

def regionLocalSet (q : ℕ) [NeZero q] (Y : Set (Fin d → ℤ)) : Set (QuasiLocal d q) :=
  {A | ∃ D : Finset (Fin d → ℤ), (D : Set (Fin d → ℤ)) ⊆ Y ∧
    A ∈ Set.range (regionToAmbient (quasiInclusion d q) D)}

def quasiRegion (q : ℕ) [NeZero q] (Y : Set (Fin d → ℤ)) : Set (QuasiLocal d q) :=
  closure (regionLocalSet q Y)

theorem quasiRegion_mono {X Y : Set (Fin d → ℤ)} (h : X ⊆ Y) :
    quasiRegion q X ⊆ quasiRegion q Y := by
  apply closure_mono
  rintro A ⟨D,hD,hA⟩
  exact ⟨D,hD.trans h,hA⟩

theorem quasiRegion_finite (D : Finset (Fin d → ℤ)) :
    quasiRegion q (D : Set (Fin d → ℤ)) =
      Set.range (regionToAmbient (quasiInclusion d q) D) := by
  have hi : Isometry (regionToAmbient (quasiInclusion d q) D) := by
    apply Isometry.of_dist_eq
    intro A B
    rw [dist_eq_norm,dist_eq_norm,← map_sub,regionToAmbient_norm _ quasiInclusion_norm (NeZero.pos q)]
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hi.isClosedEmbedding.isClosed_range
    rintro A ⟨W,hW,B,rfl⟩
    have h : W ⊆ D := hW
    exact ⟨regionEmbed h q B,regionToAmbient_comp _ quasiInclusion_comp h B⟩
  · exact fun _ hA => subset_closure ⟨D,Set.Subset.rfl,hA⟩

theorem quasiRegion_exterior (D : Finset (Fin d → ℤ)) :
    quasiRegion q (D : Set (Fin d → ℤ))ᶜ =
      quasiExterior (quasiInclusion d q) D := by
  apply congrArg closure
  ext A
  change (∃ W : Finset (Fin d → ℤ), (W : Set (Fin d → ℤ)) ⊆ (D : Set (Fin d → ℤ))ᶜ ∧
    A ∈ Set.range (regionToAmbient (quasiInclusion d q) W)) ↔ _
  apply exists_congr
  intro W
  exact and_congr_left' (by
    rw [Finset.disjoint_left]
    exact ⟨fun h _ hy hw => h hw hy,fun h _ hw hy => h hy hw⟩)

theorem quasiRegion_univ (d q : ℕ) [NeZero q] :
    quasiRegion q (Set.univ : Set (Fin d → ℤ)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro A
  refine closure_mono ?_ (quasiInclusion_dense d q A)
  intro B hB
  obtain ⟨n,C,rfl⟩ := Set.mem_iUnion.mp hB
  exact ⟨latticeBox d n,Set.subset_univ _,C,regionToAmbient_box _ quasiInclusion_comp n C⟩

end StationaryStates.Common
