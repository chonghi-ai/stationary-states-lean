import StationaryStates.Common.MatchedBound
import StationaryStates.Common.MatchedTime

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {P L : BoxPredual d q} {γ : BoxEquilibrium d q} {k : ℝ}

theorem BoxDivergenceDecay.rescale (hg : BoxDivergenceDecay P γ k)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ N X, L N X = (r:ℂ) • P N X) :
    BoxDivergenceDecay L γ (k*r) := by
  intro N hN t ht ρ σ he
  rw [opExp_time_scale t r _ _ (h N)] at he
  simpa only [neg_mul,mul_assoc] using hg N hN (r*t) (mul_nonneg hr ht) ρ σ he

theorem BoxRenyiDecay.rescale (hg : BoxRenyiDecay P γ k)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ N X, L N X = (r:ℂ) • P N X) :
    BoxRenyiDecay L γ (k*r) := by
  intro N hN ρ t ht
  rw [opExp_time_scale t r _ _ (h N)]
  simpa only [neg_mul,mul_assoc] using hg N hN ρ (r*t) (mul_nonneg hr ht)

end StationaryStates.Common
