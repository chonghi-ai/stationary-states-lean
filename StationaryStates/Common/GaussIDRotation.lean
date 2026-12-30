import StationaryStates.Common.GaussIDMix

/-! B Remark 8.5. Transport the real change of coupling coordinates
through the actual jump, both frequency integrals and the drift. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {ι α δ : Type} [Fintype α] [DecidableEq α] [Fintype δ]
    (O : δ → α → ℝ) (r : ℝ)
    (hO : ∀ i j, ∑ a, O a i * O a j = if i = j then r else 0)

variable [Fintype ι] [DecidableEq ι] {b : ℝ} (hb : 0 < b)
    (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (S : α → Obs ι)

omit [DecidableEq α] [Fintype δ] in
include hb hH in
theorem litJump_mix (ω : ℝ) (a : δ) :
    litJump b ω H (litMix O S a) = litMix O (fun i => litJump b ω H (S i)) a := by
  let h := litJump_basis hb ω H hH _ _ (box_diagonal H hH)
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [h]
  simp only [litMix, map_sum, map_smul, h]
  ext i j : 2
  simp only [energyFilter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

omit [DecidableEq α] [DecidableEq ι] in
theorem litMix_integral (f : Obs ι → ℝ → Obs ι)
    (hi : ∀ A, Integrable (f A) volume)
    (h : ∀ ω, (∑ a, f (litMix O S a) ω) = (r : ℂ) • ∑ i, f (S i) ω) :
    (∑ a, ∫ ω, f (litMix O S a) ω) = (r : ℂ) • ∑ i, ∫ ω, f (S i) ω := by
  rw [← integral_finset_sum _ (fun a _ => hi (litMix O S a)),
    ← integral_finset_sum _ (fun i _ => hi (S i)), funext h, integral_smul]

include hO hb hH in
theorem litQ_mix : litQ b H (litMix O S) = (r : ℂ) • litQ b H S := by
  refine litMix_integral O r S (litSquare b H)
    (fun A => (litSquare_basis hb H hH _ _ (box_diagonal H hH) A).1) ?_
  intro ω
  simp only [litSquare, litJump_mix O hb H hH S, ← Finset.smul_sum,
    litMix_square O r hO]
  exact smul_comm _ _ _

include hO hb hH in
theorem litTransition_mix (ρ : Obs ι) :
    (∑ a, ∫ ω, litTransition b H (litMix O S a) ρ ω) =
      (r : ℂ) • ∑ i, ∫ ω, litTransition b H (S i) ρ ω := by
  refine litMix_integral O r S (fun A => litTransition b H A ρ)
    (fun A => (litTransition_basis hb H hH _ _ (box_diagonal H hH) A ρ).1) ?_
  intro ω
  simp only [litTransition, litJump_mix O hb H hH S, ← Finset.smul_sum,
    litMix_transition O r hO]
  exact smul_comm _ _ _

theorem litK_scale (Q : Obs ι) :
    litK b E U ((r : ℂ) • Q) = (r : ℂ) • litK b E U Q := by
  apply EquivLike.injective (basisChange U)
  ext i j : 2
  rw [litK_entry, map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, litK_entry,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

include hO hb hH hd in
theorem litPreGen_mix (ρ : Obs ι) :
    litPreGen b H E U (litMix O S) ρ = (r : ℂ) • litPreGen b H E U S ρ := by
  rw [litPreGen_drift hb H hH E U hd, litPreGen_drift hb H hH E U hd,
    litTransition_mix O r hO hb H hH S, litQ_mix O r hO hb H hH S, litK_scale,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_sub]

end StationaryStates.Common
