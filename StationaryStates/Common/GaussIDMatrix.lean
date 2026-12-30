import StationaryStates.Common.GaussIDEntries

/-! B L1740–1759. Compare the transition operator and its adjoint at one
in any spectral frame. The input and the coupling may be arbitrary matrices. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

def litScaledEnergy {ι : Type} (b : ℝ) (E : ι → ℝ) (i : ι) : ℝ := litScale b * E i

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b : ℝ} (hb : 0 < b) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))

def litTransition (b : ℝ) (H A ρ : Obs ι) (ω : ℝ) : Obs ι :=
  (litGamma b ω : ℂ) • (litJump b ω H A * ρ * (litJump b ω H A)ᴴ)

def litSquare (b : ℝ) (H A : Obs ι) (ω : ℝ) : Obs ι :=
  (litGamma b ω : ℂ) • ((litJump b ω H A)ᴴ * litJump b ω H A)

theorem litIntegrals_matrix {f g : ℝ → Obs ι}
    (h : ∀ i j, LitIntegrals (fun ω => basisChange U (f ω) i j) (fun s => g s i j)) :
    Integrable f volume ∧ Integrable g (gaussianReal 0 1) ∧
    basisChange U (∫ ω, f ω) = (litRate : ℂ) • (∫ s, g s ∂gaussianReal 0 1) := by
  have hf := (basisChange_integrable_iff U).mp
    (obs_integrable (fun i j => (h i j).1))
  have hg := obs_integrable (f := g) (fun i j => (h i j).2.1)
  refine ⟨hf, hg, Matrix.ext (fun i j => ?_)⟩
  rw [basisChange_integral_entry U hf, Matrix.smul_apply, smul_eq_mul, obs_integral_entry hg]
  exact (h i j).2.2

include hb hH hd in
theorem litTransition_basis (A ρ : Obs ι) :
    let J (s : ℝ) := energyJump litBeta litKappa s (litScaledEnergy b E) (basisChange U A)
    Integrable (litTransition b H A ρ) volume ∧
    basisChange U (∫ ω, litTransition b H A ρ ω) =
      (litRate : ℂ) • (∫ s, J s * basisChange U ρ * (J s)ᴴ ∂gaussianReal 0 1) := by
  dsimp only
  suffices h : ∀ i j, LitIntegrals (fun ω => basisChange U (litTransition b H A ρ ω) i j)
      (fun s => (energyJump litBeta litKappa s (litScaledEnergy b E) (basisChange U A) *
        basisChange U ρ *
        (energyJump litBeta litKappa s (litScaledEnergy b E) (basisChange U A))ᴴ) i j) from
    ⟨(litIntegrals_matrix U h).1, (litIntegrals_matrix U h).2.2⟩
  intro i j
  simp only [litTransition, map_smul, map_mul, basisChange_adjoint, litJump_basis hb _ H hH E U hd,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply,
    Finset.mul_sum, energyJump, energyFilter, Matrix.of_apply, litScaledEnergy, ← mul_sub]
  exact litIntegrals_sum fun k => litIntegrals_sum fun l =>
    litIntegrals_entry hb (E i - E l) (E j - E k) _ _ _

include hb hH hd in
theorem litSquare_basis (A : Obs ι) :
    let J (s : ℝ) := energyJump litBeta litKappa s (litScaledEnergy b E) (basisChange U A)
    Integrable (litSquare b H A) volume ∧
    basisChange U (∫ ω, litSquare b H A ω) =
      (litRate : ℂ) • (∫ s, (J s)ᴴ * J s ∂gaussianReal 0 1) := by
  dsimp only
  suffices h : ∀ i j, LitIntegrals (fun ω => basisChange U (litSquare b H A ω) i j)
      (fun s => ((energyJump litBeta litKappa s (litScaledEnergy b E) (basisChange U A))ᴴ *
        energyJump litBeta litKappa s (litScaledEnergy b E) (basisChange U A)) i j) from
    ⟨(litIntegrals_matrix U h).1, (litIntegrals_matrix U h).2.2⟩
  intro i j
  simp only [litSquare, map_smul, map_mul, basisChange_adjoint, litJump_basis hb _ H hH E U hd,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, energyJump, energyFilter, Matrix.of_apply, litScaledEnergy, ← mul_sub]
  exact litIntegrals_sum fun k => litIntegrals_square hb (E k - E i) (E k - E j) _ _

end StationaryStates.Common
