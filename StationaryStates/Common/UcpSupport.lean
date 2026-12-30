import StationaryStates.Common.UcpModule

/-! A v5 L847–851. The support definition only requires the right-module
identity on inputs in the support algebra. It implies invariance of every
larger local matrix algebra. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    {X W : Finset (Fin d → ℤ)} {Q : E →L[ℂ] E}

def AmbientSupported (X : Finset (Fin d → ℤ)) (Q : E →L[ℂ] E) : Prop :=
  (∀ A, ∃ B, Q (regionToAmbient ι X A) = regionToAmbient ι X B) ∧
  ∀ A B, B ∈ quasiExterior ι X →
    Q (regionToAmbient ι X A * B) = Q (regionToAmbient ι X A) * B

theorem ambientSupported_kill (hQ : AmbientSupported ι X Q) (h1 : Q 1 = 0)
    {B : E} (hB : B ∈ quasiExterior ι X) : Q B = 0 := by
  simpa only [map_one, one_mul, h1, zero_mul] using hQ.2 1 B hB

include hiso hcomp hdense in
theorem quasiSite_supported (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) (hs : SystemSupport T) {x : Fin d → ℤ} (hx : x ∈ X) :
    AmbientSupported ι X (quasiSite ι T X x) := by
  exact ⟨fun A => ⟨T X X x A,
    quasiSite_region ι hiso hcomp hdense T hc hb hx (Finset.Subset.refl X) A⟩,
    fun _ _ hB => quasiSite_module ι hiso hcomp hdense T hc hb hs hx _ hB⟩

include hcomp in
theorem ambientSupported_inner (hQ : AmbientSupported ι X Q) (h : X ⊆ W)
    (A : LocalObs X q) (B : LocalObs (W \ X) q) :
    ∃ C : LocalObs X q,
      Q (regionToAmbient ι W (regionEmbed h q A * regionEmbed Finset.sdiff_subset q B)) =
        regionToAmbient ι W (regionEmbed h q C * regionEmbed Finset.sdiff_subset q B) := by
  obtain ⟨C,hC⟩ := hQ.1 A
  refine ⟨C, ?_⟩
  rw [map_mul (regionToAmbient ι W), map_mul (regionToAmbient ι W), regionToAmbient_comp ι hcomp h, regionToAmbient_comp ι hcomp h,
    regionToAmbient_comp ι hcomp Finset.sdiff_subset,
    hQ.2 A _ (quasiExterior_of_disjoint ι Finset.disjoint_sdiff B), hC]

include hcomp in
theorem ambientSupported_invariant (hQ : AmbientSupported ι X Q) (h : X ⊆ W)
    (A : LocalObs W q) :
    Q (regionToAmbient ι W A) ∈ LinearMap.range (regionToAmbient ι W).toAlgHom.toLinearMap := by
  rw [Matrix.matrix_eq_sum_single A, map_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [single_region_split h Finset.sdiff_subset rfl q i j]
  obtain ⟨C,hC⟩ := ambientSupported_inner ι hcomp hQ h
    (Matrix.single (restrictCfg h i) (restrictCfg h j) (A i j))
    (Matrix.single (restrictCfg Finset.sdiff_subset i) (restrictCfg Finset.sdiff_subset j) 1)
  exact ⟨_,hC.symm⟩

end StationaryStates.Common
