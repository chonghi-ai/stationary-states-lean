import StationaryStates.Common.ExtendLocal

/-! Passage from compatible uniformly bounded box maps to the quasi-local completion. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ∀ n : ℕ, LocalObs (latticeBox d n) q →L[ℂ] F)
    (hf : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      f n (regionEmbed (latticeBox_mono h) q A) = f m A)
    (C : ℝ) (hb : ∀ n A, ‖f n A‖ ≤ C * ‖A‖)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))

include hb in
theorem boxFamilyLinear_bound (x : boxLocalSpace ι hcomp) :
    ‖boxFamilyLinear ι hiso hcomp f hf x‖ ≤ C * ‖x‖ := by
  obtain ⟨n,A,ha⟩ := boxLocalSpace_repr ι hcomp x
  change ‖boxFamilyValue ι hiso hcomp f hf x‖ ≤ C * ‖(x : E)‖
  rw [boxFamilyValue_eq ι hiso hcomp f hf _ ha, ← ha, hiso]
  exact hb n A

def boxFamilyContinuous : boxLocalSpace ι hcomp →L[ℂ] F :=
  (boxFamilyLinear ι hiso hcomp f hf).mkContinuous C
    (boxFamilyLinear_bound ι hiso hcomp f hf C hb)

variable [CompleteSpace F]

def boxFamilyExtend : E →L[ℂ] F :=
  (boxFamilyContinuous ι hiso hcomp f hf C hb).extend (boxLocalSpace ι hcomp).subtypeL

include hdense in
theorem boxFamilyExtend_apply (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    boxFamilyExtend ι hiso hcomp f hf C hb (ι n A) = f n A := by
  let x : boxLocalSpace ι hcomp := ⟨ι n A, Set.mem_iUnion.mpr ⟨n,A,rfl⟩⟩
  have hd : DenseRange (boxLocalSpace ι hcomp).subtypeL := hdense.denseRange_val
  have he : IsUniformInducing (boxLocalSpace ι hcomp).subtypeL :=
    isUniformEmbedding_subtype_val.isUniformInducing
  exact ((boxFamilyContinuous ι hiso hcomp f hf C hb).extend_eq hd he x).trans
    (boxFamilyValue_eq ι hiso hcomp f hf x rfl)

include hdense in
theorem boxFamilyExtend_opNorm (hC : 0 ≤ C) : ‖boxFamilyExtend ι hiso hcomp f hf C hb‖ ≤ C := by
  have hd : DenseRange (boxLocalSpace ι hcomp).subtypeL := hdense.denseRange_val
  have he : ∀ x : boxLocalSpace ι hcomp, ‖x‖ ≤ ((1 : NNReal) : ℝ) *
      ‖(boxLocalSpace ι hcomp).subtypeL x‖ := by
    intro x
    simp
  have h := (boxFamilyContinuous ι hiso hcomp f hf C hb).opNorm_extend_le hd he
  rw [NNReal.coe_one,one_mul] at h
  exact h.trans ((boxFamilyContinuous ι hiso hcomp f hf C hb).opNorm_le_bound hC
    (boxFamilyLinear_bound ι hiso hcomp f hf C hb))

omit [CompleteSpace F] in
include hdense in
theorem denseBoxes_ext (P Q : E →L[ℂ] F) (heq : ∀ n A, P (ι n A) = Q (ι n A)) : P = Q := by
  have h : (P : E → F) = Q := by
    apply hdense.denseRange_val.equalizer P.continuous Q.continuous
    funext x
    obtain ⟨n,A,ha⟩ := Set.mem_iUnion.mp x.property
    change P (x : E) = Q (x : E)
    rw [← ha, heq]
  exact ContinuousLinearMap.ext (congrFun h)

include hdense in
theorem boxFamilyExtend_unique (P : E →L[ℂ] F)
    (heq : ∀ n A, P (ι n A) = f n A) : P = boxFamilyExtend ι hiso hcomp f hf C hb :=
  denseBoxes_ext ι hdense P _ fun n A =>
    (heq n A).trans (boxFamilyExtend_apply ι hiso hcomp f hf C hb hdense n A).symm

end StationaryStates.Common
