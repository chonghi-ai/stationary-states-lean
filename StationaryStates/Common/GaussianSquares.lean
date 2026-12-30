import StationaryStates.Common.CorrectedDefect
import StationaryStates.Common.CommIntegral
import StationaryStates.Common.DefectIntegral

/-! The time-dependent unit correction integrates to zero by the Gaussian
average of the jump squares. The integrand need not vanish pointwise. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The product defect of the averaged generator is a sum of genuine
Bochner integrals of commutator squares. -/
theorem energyGen_commutator_squares (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) (A : Obs ι) :
    energyGen β κ E F (Aᴴ * A) - (energyGen β κ E F A)ᴴ * A - Aᴴ * energyGen β κ E F A =
      ∑ a, ∫ s : ℝ,
        (A * energyJump β κ s E (F a) - energyJump β κ s E (F a) * A)ᴴ *
        (A * energyJump β κ s E (F a) - energyJump β κ s E (F a) * A)
        ∂gaussianReal 0 1 := by
  let V := fun s a => energyJump β κ s E (F a)
  let G := fun s => genMap (V s) (energyK β κ E F)
  let L := energyGen β κ E F
  calc
    _ = L (Aᴴ * A) - (L A)ᴴ * A - Aᴴ * L A + Aᴴ * L 1 * A := by
      simp only [L, energyGen_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    _ = ∫ s, G s (Aᴴ * A) - (G s A)ᴴ * A - Aᴴ * G s A + Aᴴ * G s 1 * A
        ∂gaussianReal 0 1 :=
      (integral_defect (energyGen_integrable β κ E F (Aᴴ * A))
        (energyGen_integrable β κ E F A) (energyGen_integrable β κ E F 1) A).symm
    _ = ∫ s, ∑ a, (A * V s a - V s a * A)ᴴ * (A * V s a - V s a * A)
        ∂gaussianReal 0 1 :=
      integral_congr_ae (Filter.Eventually.of_forall fun s =>
        genMap_corrected_defect (V s) (energyK β κ E F) A)
    _ = _ := integral_finset_sum _ (fun a _ => energyComm_integrable β κ E (F a) A)

/-- Cyclicity puts the weight between the two factors of each square. -/
theorem weightedTrace_integral_square_nonneg (γ : Density ι)
    {μ : Measure ℝ} (C : ℝ → Obs ι) (hc : Integrable (fun s => (C s)ᴴ * C s) μ) :
    0 ≤ (γ.mat * (∫ s, (C s)ᴴ * C s ∂μ)).trace.re := by
  let t := ((Matrix.traceLinearMap ι ℝ ℂ).comp
    (LinearMap.mulLeft ℝ γ.mat)).toContinuousLinearMap
  have ht : Integrable (fun s => (γ.mat * ((C s)ᴴ * C s)).trace) μ :=
    t.integrable_comp hc
  have hre : (∫ s, (γ.mat * ((C s)ᴴ * C s)).trace.re ∂μ) =
      (∫ s, (γ.mat * ((C s)ᴴ * C s)).trace ∂μ).re := integral_re ht
  rw [trace_mul_integral hc, ← hre]
  apply integral_nonneg
  intro s
  change 0 ≤ (γ.mat * ((C s)ᴴ * C s)).trace.re
  rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (γ.positive.mul_mul_conjTranspose_same (C s)).trace_nonneg).1

end StationaryStates.Common
