import StationaryStates.Common.UcpTwirlHaar

/-! Every matrix commuting with the images of all unitaries commutes
with the full image. Differentiate the unitary paths of the Hermitian
real and imaginary parts. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (j : Obs α →⋆ₐ[ℂ] Obs ι) (S : Obs ι)

theorem twirl_commute_hermitian (h : ∀ U : unitary (Obs α), Commute S (j U.val))
    (A : Obs α) (hA : A.IsHermitian) : Commute S (j A) := by
  let e := (j.toAlgHom.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hd : HasDerivAt (relativePhase A) (Complex.I • A) 0 := by
    simpa only [relativePhase, zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_exp_smul_const (Complex.I • A) (0 : ℝ)
  have hj : HasDerivAt (fun t => j (relativePhase A t)) (j (Complex.I • A)) 0 :=
    e.hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun t => S * j (relativePhase A t)) = (fun t => j (relativePhase A t) * S) :=
    funext fun t => (h ⟨_,relativePhase_unitary A hA t⟩).eq
  have hp := hj.const_mul S
  rw [he] at hp
  have hmul := hp.unique (hj.mul_const S)
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul] at hmul
  exact (smul_right_injective _ Complex.I_ne_zero) hmul

theorem twirl_commute (h : ∀ U : unitary (Obs α), Commute S (j U.val)) (A : Obs α) :
    Commute S (j A) := by
  have hr : Commute S (j (realPart A).val) :=
    twirl_commute_hermitian j S h _ (realPart A).property
  have hi : Commute S (j (imaginaryPart A).val) :=
    twirl_commute_hermitian j S h _ (imaginaryPart A).property
  rw [← realPart_add_I_smul_imaginaryPart A, map_add, map_smul]
  exact hr.add_right (hi.smul_right Complex.I)

theorem matrix_twirl [Nonempty α] (δ : ℝ)
    (hc : ∀ A : Obs α, ‖S * j A - j A * S‖ ≤ δ * ‖A‖) :
    ∃ T : Obs ι, ‖S - T‖ ≤ δ ∧ ∀ A, Commute T (j A) := by
  obtain ⟨T,hT,h⟩ := matrix_unitary_twirl j S δ hc
  exact ⟨T,hT,twirl_commute j T h⟩

end StationaryStates.Common
