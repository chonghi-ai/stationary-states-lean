import StationaryStates.Common.UcpSupport

/-! Restrict a supported bounded map to a larger finite matrix algebra. The
ambient inclusion is isometric, so the restriction has no greater norm. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] {α : Type} [Fintype α] [DecidableEq α]
    {j : Obs α →⋆ₐ[ℂ] E} (hj : ∀ A, ‖j A‖ = ‖A‖)
    {L : Obs α →ₗ[ℂ] Obs α} {Q : E →L[ℂ] E} (he : ∀ A, Q (j A) = j (L A))

include hj in
theorem ambient_embed_injective : Function.Injective j := by
  intro A B h
  rw [← sub_eq_zero, ← norm_eq_zero, ← hj, map_sub, h, sub_self, norm_zero]

include hj he in
theorem ambient_restriction_norm : ‖L.toContinuousLinearMap‖ ≤ ‖Q‖ := by
  refine L.toContinuousLinearMap.opNorm_le_bound (norm_nonneg _) ?_
  intro A
  change ‖L A‖ ≤ ‖Q‖ * ‖A‖
  rw [← hj (L A), ← he, ← hj A]
  exact Q.le_opNorm _

include hj he in
theorem ambient_restriction_kill (h1 : Q 1 = 0) : L 1 = 0 := by
  apply ambient_embed_injective hj
  rw [← he, map_one, h1, map_zero]

variable {d q : ℕ} (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hq : 1 ≤ q) {X W : Finset (Fin d → ℤ)}

include hiso hcomp hq in
theorem ambientSupported_restrict (h : X ⊆ W) (hQ : AmbientSupported ι X Q) :
    ∃ P : LocalObs W q →ₗ[ℂ] LocalObs W q, BoxSupported h P ∧
      ∀ A, Q (regionToAmbient ι W A) = regionToAmbient ι W (P A) := by
  let j := regionToAmbient ι W
  have hj : Function.Injective j :=
    ambient_embed_injective (j := j) (regionToAmbient_norm ι hiso hq W)
  have hr (A : LocalObs W q) : ∃ B, Q (j A) = j B := by
    obtain ⟨B,hB⟩ := ambientSupported_invariant ι hcomp hQ h A
    exact ⟨B,hB.symm⟩
  choose f hf using hr
  let P : LocalObs W q →ₗ[ℂ] LocalObs W q :=
    { toFun := f
      map_add' := by
        intro A B
        apply hj
        rw [← hf, map_add, map_add, map_add, hf, hf]
      map_smul' := by
        intro c A
        apply hj
        rw [← hf, map_smul, map_smul, map_smul, hf, RingHom.id_apply] }
  have hp (A : LocalObs W q) : Q (regionToAmbient ι W A) = regionToAmbient ι W (P A) := hf A
  refine ⟨P,⟨?_,?_⟩,hp⟩
  · intro A
    obtain ⟨B,hB⟩ := hQ.1 A
    refine ⟨B, hj ?_⟩
    unfold j
    rw [← hp, regionToAmbient_comp ι hcomp, regionToAmbient_comp ι hcomp, hB]
  · intro A B
    apply hj
    unfold j
    rw [← hp, map_mul (regionToAmbient ι W), map_mul (regionToAmbient ι W), ← hp,
      regionToAmbient_comp ι hcomp h, regionToAmbient_comp ι hcomp Finset.sdiff_subset,
      hQ.2 A _ (quasiExterior_of_disjoint ι Finset.disjoint_sdiff B)]

end StationaryStates.Common
