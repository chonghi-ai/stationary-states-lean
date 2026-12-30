import StationaryStates.Batch52

/-! The trace dual of any UCP map preserves all density matrices.
Positivity is tested on rank-one operators, without assuming full rank. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {L P : Obs ι →ₗ[ℂ] Obs ι}

theorem IsCP.positive (h : IsCP L) {A : Obs ι} (ha : A.PosSemidef) :
    (L A).PosSemidef := by
  have h' := h Unit (fun _ _ => A) (ha.submatrix (fun i : Unit × ι => i.2))
  exact h'.submatrix (fun i => ((),i))

variable [DecidableEq ι]

theorem IsCP.adjoint (h : IsCP L) (A : Obs ι) : (L A)ᴴ = L Aᴴ := by
  have hp := h.two _ _ _ _ ((norm_sq_le_iff_block A (sq_nonneg ‖A‖)).mp le_rfl)
  exact (isHermitian_fromBlocks_iff.mp hp.isHermitian).2.1

theorem posSemidef_trace_product {A B : Obs ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have h := (hb.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg
  rwa [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, Matrix.trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self A ha.nonneg] at h

theorem traceDual_positive (hd : IsTraceDual L P) (hcp : IsCP L) {R : Obs ι}
    (hr : R.PosSemidef) : (P R).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨eq_of_trace_tests ?_, ?_⟩
  · intro X
    have h := congrArg star (hd R Xᴴ)
    rw [← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hcp.adjoint, Matrix.conjTranspose_conjTranspose, hr.isHermitian.eq,
      Matrix.trace_mul_comm X, Matrix.trace_mul_comm (L X), ← hd] at h
    exact h
  · intro x
    have h := posSemidef_trace_product hr (hcp.positive (posSemidef_vecMulVec_self_star x))
    rwa [← hd, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h

theorem traceDual_density (hd : IsTraceDual L P) (hcp : IsCP L) (h1 : L 1 = 1)
    (ρ : Density ι) : ∃ σ : Density ι, σ.mat = P ρ.mat := by
  have hn : (P ρ.mat).trace = 1 := by
    simpa only [h1, Matrix.mul_one, ρ.normalized] using hd ρ.mat 1
  exact ⟨⟨P ρ.mat, traceDual_positive hd hcp ρ.positive, hn⟩,rfl⟩

theorem gkFlow_density (hd : IsTraceDual L P) (hg : GKForm L) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Density ι) : ∃ σ : Density ι, σ.mat = opExp t P ρ.mat :=
  traceDual_density (opExp_dual t L P hd) (gkForm_cp hg ht) (gkForm_unital hg t) ρ

end StationaryStates.Common
