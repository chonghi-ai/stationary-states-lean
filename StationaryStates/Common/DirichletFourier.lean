import StationaryStates.Common.DirichletForm

/-! A Lemma 5.2. The real and frequency integrations can be separated
term by term in a finite family. The q-kernel is evaluated only in the
open strip, where it is integrable. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter

variable {ξ : Type} [Fintype ξ]

def epWave (ν : ξ → ℝ) (A : ξ → ℂ) (u : ℝ) : ℂ :=
  ∑ p, Complex.exp (Complex.I * (u : ℂ) * (ν p : ℂ)) * A p

def epAverage (β r : ℝ) (ν : ξ → ℝ) (A : ξ → ℂ) : ℂ :=
  ∑ p, (entropySymbol β r (ν p) : ℂ) * A p

theorem epWave_average {β r : ℝ} (hβ : 0 < β) (hr : |r| < 1/2)
    (ν : ξ → ℝ) (A : ξ → ℂ) :
    Integrable (fun u => (entropyQ β r u : ℂ) * epWave ν A u) volume ∧
    (∫ u, (entropyQ β r u : ℂ) * epWave ν A u) = epAverage β r ν A := by
  have hi (p : ξ) : Integrable (fun u => (entropyQ β r u : ℂ) *
      Complex.exp (Complex.I * (u : ℂ) * (ν p : ℂ)) * A p) volume :=
    (kernelPhase_integrable _ (entropyQ_integrable hβ hr).ofReal _).mul_const _
  simp only [epWave, Finset.mul_sum, ← mul_assoc (entropyQ β r _ : ℂ)]
  refine ⟨integrable_finset_sum _ (fun p _ => hi p), ?_⟩
  rw [integral_finset_sum _ (fun p _ => hi p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_mul_const]
  exact congrArg (fun z => z * A p) (entropyQ_hat hβ hr (ν p))

theorem epWave_interval {β r : ℝ} (hβ : 0 < β) (hr : |r| < 1/2)
    (ν : ξ → ℝ) (A : ℝ → ξ → ℂ) (hc : ∀ p, Continuous (fun s => A s p)) (a b : ℝ) :
    (∫ u, (entropyQ β r u : ℂ) * (∫ s in a..b, epWave ν (A s) u)) =
      ∫ s in a..b, epAverage β r ν (A s) := by
  let B := fun p => ∫ s in a..b, A s p
  have he (u) : (∫ s in a..b, epWave ν (A s) u) = epWave ν B u := by
    unfold epWave
    rw [intervalIntegral.integral_finset_sum (f := fun p s =>
      Complex.exp (Complex.I * (u : ℂ) * (ν p : ℂ)) * A s p) (fun p _ =>
      (continuous_const.mul (hc p)).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
  simp_rw [he]
  rw [(epWave_average hβ hr ν B).2]
  unfold epAverage
  rw [intervalIntegral.integral_finset_sum (f := fun p s =>
    (entropySymbol β r (ν p) : ℂ) * A s p) (fun p _ =>
    (continuous_const.mul (hc p)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun p _ => (intervalIntegral.integral_const_mul _ _).symm

end StationaryStates.Common
