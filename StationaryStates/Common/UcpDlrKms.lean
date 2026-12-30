import StationaryStates.Common.UcpDlrOrbit

/-! Testing the KMS identity with a local observable and an arbitrarily
large measurement region is sufficient. The path is independent of the
chosen covering region by uniqueness of analytic continuation. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

def dlrLocalAlgebra : StarSubalgebra ℂ (QuasiLocal 2 2) where
  carrier := {A | ∃ X, ∃ B : LocalObs X 2, regionToAmbient (quasiInclusion 2 2) X B = A}
  add_mem' := by
    intro C D hC hD
    obtain ⟨X,A,ha⟩ := hC
    obtain ⟨Y,B,hb⟩ := hD
    let h : X ⊆ X ∪ Y := Finset.subset_union_left
    let g : Y ⊆ X ∪ Y := Finset.subset_union_right
    let I := quasiInclusion 2 2
    exact ⟨X ∪ Y, regionEmbed h 2 A + regionEmbed g 2 B,
      (map_add (regionToAmbient I (X ∪ Y)) _ _).trans (congrArg₂ (· + ·)
        ((regionToAmbient_comp I quasiInclusion_comp h A).trans ha)
        ((regionToAmbient_comp I quasiInclusion_comp g B).trans hb))⟩
  mul_mem' := by
    intro C D hC hD
    obtain ⟨X,A,ha⟩ := hC
    obtain ⟨Y,B,hb⟩ := hD
    let h : X ⊆ X ∪ Y := Finset.subset_union_left
    let g : Y ⊆ X ∪ Y := Finset.subset_union_right
    let I := quasiInclusion 2 2
    exact ⟨X ∪ Y, regionEmbed h 2 A * regionEmbed g 2 B,
      (map_mul (regionToAmbient I (X ∪ Y)) _ _).trans (congrArg₂ (· * ·)
        ((regionToAmbient_comp I quasiInclusion_comp h A).trans ha)
        ((regionToAmbient_comp I quasiInclusion_comp g B).trans hb))⟩
  algebraMap_mem' := fun z => ⟨∅,algebraMap ℂ (LocalObs (∅ : Finset (Fin 2 → ℤ)) 2) z,
    (regionToAmbient (quasiInclusion 2 2) ∅).toAlgHom.commutes z⟩
  star_mem' := by
    rintro _ ⟨X,A,ha⟩
    exact ⟨X,star A,(map_star _ _).trans (congrArg star ha)⟩

theorem dlrLocalAlgebra_dense : Dense (dlrLocalAlgebra : Set (QuasiLocal 2 2)) := by
  apply Dense.mono _ (quasiInclusion_dense 2 2)
  intro A hA
  obtain ⟨n,B,rfl⟩ := Set.mem_iUnion.mp hA
  exact ⟨_,B,regionToAmbient_box _ quasiInclusion_comp n B⟩

variable {β J : ℝ} {ν : QuasiLocal 2 2 →L[ℂ] ℂ}

def DlrExchange (β J : ℝ) (ν : QuasiLocal 2 2 →L[ℂ] ℂ) : Prop :=
  let I := quasiInclusion 2 2
  ∀ (X Y : Finset (Fin 2 → ℤ)) (h : DlrCover 1 X Y) (B : LocalObs X 2) (A : LocalObs Y 2),
    ν (regionToAmbient I Y A * dlrPath J h B ((β:ℂ)*Complex.I)) =
      ν (regionToAmbient I X B * regionToAmbient I Y A)

theorem EntireKMS.dlrExchange
    (hk : EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν) :
    DlrExchange β J ν := by
  intro X Y h B A
  let I := quasiInclusion 2 2
  have he := hk.2 (regionToAmbient I Y A) (dlrPath J h B)
    (dlrPath_differentiable J h B) (fun t => by rw [dlrPath_zero]; exact dlrPath_real J h B t)
  rwa [dlrPath_zero] at he

theorem DlrExchange.entire (he : DlrExchange β J ν) (hν : QuasiState ν) :
    EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν := by
  have ht := thermalAction_lattice _ (isingInteraction_hermitian J) (by decide) 1
    (isingInteraction_range J) le_rfl (isingInteraction_translates J)
  apply (denseKMS_iff_entireKMS ht).mp
  refine ⟨hν,dlrLocalAlgebra,dlrLocalAlgebra_dense,?_,?_⟩
  · rintro _ ⟨X,B,rfl⟩ t
    obtain ⟨Y,h,_⟩ := dlr_cover_exists 1 X ∅
    exact ⟨Y,_,(dlrPath_real J h B t).symm⟩
  · rintro _ ⟨X,B,rfl⟩
    obtain ⟨Y,h,_⟩ := dlr_cover_exists 1 X ∅
    refine ⟨dlrPath J h B,dlrPath_differentiable J h B,dlrPath_real J h B,?_⟩
    rintro _ ⟨W,A,rfl⟩
    obtain ⟨U,g,hW⟩ := dlr_cover_exists 1 X W
    have ht' := entire_eq_of_real (dlrPath_differentiable J h B) (dlrPath_differentiable J g B)
      (fun t => (dlrPath_real J h B t).symm.trans (dlrPath_real J g B t))
    rw [ht',← regionToAmbient_comp _ quasiInclusion_comp hW]
    exact he X U g B (regionEmbed hW 2 A)

end StationaryStates.Common
