import StationaryStates.Common.GaussIDPair
import StationaryStates.Common.GaussIDFourier

/-! B L1740–1759. Two integrable matrix-entry formulas with the required
rate between their integrals. The comparison is stable under finite sums. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

def LitIntegrals (f g : ℝ → ℂ) : Prop :=
  Integrable f volume ∧ Integrable g (gaussianReal 0 1) ∧
  (∫ ω : ℝ, f ω) = (litRate : ℂ) * (∫ s : ℝ, g s ∂gaussianReal 0 1)

theorem litIntegrals_sum {α : Type} [Fintype α] {f g : ℝ → α → ℂ}
    (h : ∀ i, LitIntegrals (fun ω => f ω i) (fun s => g s i)) :
    LitIntegrals (fun ω => ∑ i, f ω i) (fun s => ∑ i, g s i) := by
  refine ⟨integrable_finset_sum _ (fun i _ => (h i).1),
    integrable_finset_sum _ (fun i _ => (h i).2.1), ?_⟩
  rw [integral_finset_sum _ (fun i _ => (h i).1),
    integral_finset_sum _ (fun i _ => (h i).2.1), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (h i).2.2)

theorem litIntegrals_entry {b : ℝ} (hb : 0 < b) (ν μ : ℝ) (a z c : ℂ) :
    LitIntegrals
      (fun ω => (litGamma b ω : ℂ) * (((litHat b (ω - ν) : ℂ) * a) * z *
        star ((litHat b (ω - μ) : ℂ) * c)))
      (fun s => (jumpMultiplier litBeta litKappa s (litScale b * ν) * a) * z *
        star (jumpMultiplier litBeta litKappa s (litScale b * μ) * c)) := by
  let x := litScale b * ν
  let y := litScale b * μ
  let w := a * z * star c
  let d : ℂ := ((fHat litBeta litKappa x * fHat litBeta litKappa y : ℝ) : ℂ) * w
  have hf (ω : ℝ) : (litGamma b ω : ℂ) * (((litHat b (ω - ν) : ℂ) * a) * z *
        star ((litHat b (ω - μ) : ℂ) * c)) = (litPair b ν μ ω : ℂ) * w := by
    simp only [litPair, w, Complex.ofReal_mul, StarMul.star_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  have hg (s : ℝ) : (jumpMultiplier litBeta litKappa s (litScale b * ν) * a) * z *
        star (jumpMultiplier litBeta litKappa s (litScale b * μ) * c) =
      Complex.exp (Complex.I * (s : ℂ) * ((x - y : ℝ) : ℂ)) * d := by
    have he : Complex.exp (Complex.I * (s : ℂ) * ((x - y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) *
          star (Complex.exp (Complex.I * (s : ℂ) * (y : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_sub]
      congr 1
      ring
    rw [he]
    simp only [jumpMultiplier, d, w, x, y, Complex.ofReal_mul, StarMul.star_mul,
      Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hf, hg]
  obtain ⟨hI, hE⟩ := litPair_complex_integral hb ν μ w
  refine ⟨hI, (standardGaussian_phase_integrable (x - y)).mul_const d, ?_⟩
  rw [hE, integral_mul_const, standardGaussian_phase_integral, litAlpha_factor]
  simp only [d, x, y, wHat, Complex.ofReal_mul, mul_assoc]

theorem litIntegrals_square {b : ℝ} (hb : 0 < b) (ν μ : ℝ) (a c : ℂ) :
    LitIntegrals
      (fun ω => (litGamma b ω : ℂ) * (star ((litHat b (ω - ν) : ℂ) * a) *
        ((litHat b (ω - μ) : ℂ) * c)))
      (fun s => star (jumpMultiplier litBeta litKappa s (litScale b * ν) * a) *
        (jumpMultiplier litBeta litKappa s (litScale b * μ) * c)) := by
  simpa only [mul_one, mul_comm (star (_ : ℂ))] using litIntegrals_entry hb μ ν c 1 a

end StationaryStates.Common
