import StationaryStates.Common.GaussIDDrift

/-! B L1666–1674, 1758–1769. Integrate the full dissipator with the
anticommutator inside, then combine it with the coherent commutator.
The resulting predual formula holds on the entire matrix algebra. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b : ℝ} (hb : 0 < b) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
variable {α : Type} [Fintype α] (S : α → Obs ι)

def litDissipator (b : ℝ) (H A ρ : Obs ι) (ω : ℝ) : Obs ι :=
  let J := litJump b ω H A
  (litGamma b ω : ℂ) • (J * ρ * Jᴴ - (1/2 : ℂ) • (Jᴴ * J * ρ + ρ * (Jᴴ * J)))

def litPreGen (b : ℝ) (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))
    (S : α → Obs ι) (ρ : Obs ι) : Obs ι :=
  let G := litG b E U (litQ b H S)
  (-Complex.I) • (G * ρ - ρ * G) + ∑ a, ∫ ω, litDissipator b H (S a) ρ ω

include hb hH in
theorem litDissipator_integral (A ρ : Obs ι) :
    Integrable (litDissipator b H A ρ) volume ∧
    (∫ ω, litDissipator b H A ρ ω) =
      (∫ ω, litTransition b H A ρ ω) -
        (1/2 : ℂ) • ((∫ ω, litSquare b H A ω) * ρ + ρ * (∫ ω, litSquare b H A ω)) := by
  let u := (1/2 : ℂ) • ((LinearMap.mulRight ℂ ρ) + LinearMap.mulLeft ℂ ρ).toContinuousLinearMap
  have ht := (litTransition_basis hb H hH _ _ (box_diagonal H hH) A ρ).1
  have hs := (litSquare_basis hb H hH _ _ (box_diagonal H hH) A).1
  have he : litDissipator b H A ρ =
      fun ω => litTransition b H A ρ ω - u (litSquare b H A ω) := by
    funext ω
    rw [litDissipator, litTransition, litSquare, map_smul, smul_sub]
    rfl
  rw [he]
  have hu := u.integrable_comp hs
  refine ⟨ht.sub' hu, ?_⟩
  rw [integral_sub ht hu, u.integral_comp_comm hs]
  rfl

include hb hH hd in
theorem litPreGen_drift (ρ : Obs ι) :
    litPreGen b H E U S ρ =
      (∑ a, ∫ ω, litTransition b H (S a) ρ ω) -
        litK b E U (litQ b H S) * ρ - ρ * (litK b E U (litQ b H S))ᴴ := by
  rw [litPreGen, litK_adjoint hb H hH E U hd S]
  simp only [(litDissipator_integral hb H hH _ ρ).2, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    litQ, litK, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

include hb hH hd in
theorem litPreGen_basis (ρ : Obs ι) :
    basisChange U (litPreGen b H E U S ρ) = (litRate : ℂ) •
      energyPreGen litBeta litKappa (litScaledEnergy b E)
        (fun a => basisChange U (S a)) (basisChange U ρ) := by
  rw [litPreGen_drift hb H hH E U hd, energyPreGen_apply]
  simp only [map_sub, map_sum, map_mul, basisChange_adjoint, litK_basis hb H hH E U hd,
    (litTransition_basis hb H hH E U hd _ ρ).2, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, smul_sub, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum]

end StationaryStates.Common
