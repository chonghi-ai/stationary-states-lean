import StationaryStates.Common.UcpExtension

/-! Complete positivity and the unit imply contractivity, without any
extra bound on the operator norm of the generator or its flow. -/
noncomputable section
namespace StationaryStates.Common

variable {E : Type} [CStarAlgebra E]

theorem cstarMatrix_diag_nonneg [PartialOrder E] [StarOrderedRing E] {r : Type} [Fintype r]
    (M : CStarMatrix r r E) (hM : 0 ≤ M) (i : r) : 0 ≤ M i i := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [CStarMatrix.mul_apply]
  exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

theorem cstarMatrix_schur_one [PartialOrder E] [StarOrderedRing E]
    (M : CStarMatrix Bool Bool E) (hM : 0 ≤ M) (h1 : M false false = 1) :
    star (M false true) * M false true ≤ M true true := by
  let V : CStarMatrix Bool Bool E := CStarMatrix.ofMatrix
    (Matrix.of fun i _ => if i then (1 : E) else -M false true)
  have h := cstarMatrix_diag_nonneg _ (star_left_conjugate_nonneg hM V) true
  have he : star (M false true) = M true false :=
    CStarMatrix.star_apply_of_isSelfAdjoint hM.isSelfAdjoint
  rw [mul_assoc] at h
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fintype.sum_bool,
    V, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Bool.false_eq_true, if_false, if_true,
    star_one, one_mul, mul_one, h1, mul_neg, add_neg_cancel, mul_zero, add_zero] at h
  rw [he]
  exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using h)

theorem ambientCP_schwarz (F : E →L[ℂ] E) (hf : IsAmbientCP F) (h1 : F 1 = 1) (A : E) :
    letI : PartialOrder E := CStarAlgebra.spectralOrder E
    letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
    star (F A) * F A ≤ F (star A * A) := by
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  let B : CStarMatrix Bool Bool E := CStarMatrix.ofMatrix
    (Matrix.of fun i j => if i then 0 else if j then A else 1)
  have hp := hf Bool (star B * B) (star_mul_self_nonneg _)
  have he : ((star B * B).map F) false false = 1 := by
    simp [B, CStarMatrix.mul_apply, CStarMatrix.star_apply, h1]
  have h := cstarMatrix_schur_one _ hp he
  simpa [B, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fintype.sum_bool] using h

theorem ambientCP_norm_le (F : E →L[ℂ] E) (hf : IsAmbientCP F) (h1 : F 1 = 1) (A : E) :
    ‖F A‖ ≤ ‖A‖ := by
  rcases subsingleton_or_nontrivial E with he | he
  · exact le_of_eq (congrArg norm (Subsingleton.elim _ _))
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  let P : E →ₚ[ℂ] E := PositiveLinearMapClass.toPositiveLinearMap (ambientCPMap F hf)
  have h : ‖F (star A * A)‖ ≤ ‖F 1‖ * ‖star A * A‖ :=
    P.norm_apply_le_of_nonneg _ (star_mul_self_nonneg _)
  have hb := (CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _)
    (ambientCP_schwarz F hf h1 A)).trans h
  rw [h1, norm_one, one_mul, CStarRing.norm_star_mul_self,
    CStarRing.norm_star_mul_self, ← sq, ← sq] at hb
  exact le_of_sq_le_sq hb (norm_nonneg _)

theorem ambientCP_opNorm_le (F : E →L[ℂ] E) (hf : IsAmbientCP F) (h1 : F 1 = 1) :
    ‖F‖ ≤ 1 :=
  F.opNorm_le_bound zero_le_one fun A => (ambientCP_norm_le F hf h1 A).trans_eq (one_mul _).symm

end StationaryStates.Common
