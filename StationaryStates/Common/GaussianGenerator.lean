import StationaryStates.Common.JumpIntegral

/-! Gaussian averages of the finite algebraic maps. The same K occurs at all
times. No normalization is imposed on an individual time slice. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- Take the two constant drift terms out once, using mass one. -/
theorem gaussian_sum_sub (f : α → ℝ → Obs ι)
    (hf : ∀ a, Integrable (f a) (gaussianReal 0 1)) (C D : Obs ι) :
    (∫ s, (∑ a, f a s) - C - D ∂gaussianReal 0 1) =
      (∑ a, ∫ s, f a s ∂gaussianReal 0 1) - C - D := by
  have hs := integrable_finset_sum Finset.univ (fun a _ => hf a)
  have hc : Integrable (fun _ : ℝ => C) (gaussianReal 0 1) := integrable_const _
  have hsc : Integrable (fun s => (∑ a, f a s) - C) (gaussianReal 0 1) := hs.sub hc
  rw [integral_sub hsc (integrable_const D)]
  rw [integral_sub hs hc, integral_finset_sum _ (fun a _ => hf a)]
  simp

variable [DecidableEq ι]
variable (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι)

theorem energyGen_integrable (A : Obs ι) :
    Integrable (fun s : ℝ =>
      genMap (fun a => energyJump β κ s E (F a)) (energyK β κ E F) A)
      (gaussianReal 0 1) := by
  simp only [genMap_apply, krausMap_apply]
  exact ((integrable_finset_sum _ (fun a _ =>
    energyJump_obs_integrable β κ E (F a) A)).sub (integrable_const _)).sub (integrable_const _)

theorem energyPreGen_integrable (ρ : Obs ι) :
    Integrable (fun s : ℝ =>
      preGenMap (fun a => energyJump β κ s E (F a)) (energyK β κ E F) ρ)
      (gaussianReal 0 1) := by
  simp only [preGenMap_apply, preKrausMap_apply]
  exact ((integrable_finset_sum _ (fun a _ =>
    energyJump_pre_integrable β κ E (F a) ρ)).sub (integrable_const _)).sub (integrable_const _)

/-- Observable generator in the energy basis. -/
def energyGen : Obs ι →ₗ[ℂ] Obs ι where
  toFun A := ∫ s : ℝ, genMap (fun a => energyJump β κ s E (F a)) (energyK β κ E F) A
    ∂gaussianReal 0 1
  map_add' A B := by
    simp only [map_add]
    exact integral_add (energyGen_integrable β κ E F A) (energyGen_integrable β κ E F B)
  map_smul' c A := by
    simp only [map_smul, RingHom.id_apply, integral_smul]

/-- Trace predual, defined on the full matrix algebra. -/
def energyPreGen : Obs ι →ₗ[ℂ] Obs ι where
  toFun ρ := ∫ s : ℝ, preGenMap (fun a => energyJump β κ s E (F a)) (energyK β κ E F) ρ
    ∂gaussianReal 0 1
  map_add' ρ σ := by
    simp only [map_add]
    exact integral_add (energyPreGen_integrable β κ E F ρ) (energyPreGen_integrable β κ E F σ)
  map_smul' c ρ := by
    simp only [map_smul, RingHom.id_apply, integral_smul]

/-- A L363 and B L377 with the sum outside the integral. -/
theorem energyGen_apply (A : Obs ι) :
    energyGen β κ E F A =
      (∑ a, ∫ s : ℝ, (energyJump β κ s E (F a))ᴴ * A * energyJump β κ s E (F a)
        ∂gaussianReal 0 1) - (energyK β κ E F)ᴴ * A - A * energyK β κ E F := by
  simp only [energyGen, LinearMap.coe_mk, AddHom.coe_mk, genMap_apply, krausMap_apply]
  exact gaussian_sum_sub _ (fun a => energyJump_obs_integrable β κ E (F a) A) _ _

/-- A L510 with the two drift factors in predual order. -/
theorem energyPreGen_apply (ρ : Obs ι) :
    energyPreGen β κ E F ρ =
      (∑ a, ∫ s : ℝ, energyJump β κ s E (F a) * ρ * (energyJump β κ s E (F a))ᴴ
        ∂gaussianReal 0 1) - energyK β κ E F * ρ - ρ * (energyK β κ E F)ᴴ := by
  simp only [energyPreGen, LinearMap.coe_mk, AddHom.coe_mk, preGenMap_apply, preKrausMap_apply]
  exact gaussian_sum_sub _ (fun a => energyJump_pre_integrable β κ E (F a) ρ) _ _

end StationaryStates.Common
