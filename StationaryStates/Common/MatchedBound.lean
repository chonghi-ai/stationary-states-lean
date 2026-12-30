import StationaryStates.Common.MixingTheorem
import StationaryStates.Common.UcpRenyiProposition
import StationaryStates.Common.MatchedEntropy

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

include hβ hr htr in
theorem box_initial_entropy (N : ℕ) (ρ : Density (Config (latticeBox d N) q)) :
    relativeEntropy ρ (gibbsBoxes β Φ hΦ N) ≤
      (latticeBox d N).card * gibbsVolumeRate q β (originInteractionNorm Φ) := by
  have hγ := gibbsLocal_marginal β hβ.le Φ hΦ (originInteractionNorm_strength Φ hr htr)
    (Finset.Subset.refl (latticeBox d N))
  rw [restrictState_self] at hγ
  refine entropy_initial_upper _ _ (gibbsLowerWeight_pos _ _ _)
    (mul_nonneg (by positivity)
      (gibbsVolumeRate_nonneg hβ.le (originInteractionNorm_nonneg Φ))) ?_ hγ
  rw [gibbsLowerWeight_log,mul_comm]

def BoxDivergenceDecay (P : BoxPredual d q) (γ : BoxEquilibrium d q) (k : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, 0 ≤ t → ∀ ρ σ : Density (Config (latticeBox d N) q),
    σ.mat = opExp t (P N) ρ.mat → relativeEntropy σ (γ N) ≤
      Real.exp (-k*t) * relativeEntropy ρ (γ N)

def BoxRenyiDecay (P : BoxPredual d q) (γ : BoxEquilibrium d q) (k : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ ρ : Density (Config (latticeBox d N) q), ∀ t : ℝ, 0 ≤ t →
    renyiTwo (γ N) (opExp t (P N) ρ.mat) ≤ Real.exp (-k*t) * renyiTwo (γ N) ρ.mat

theorem trace_sqrt_decay {m a v k t : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : m^2 ≤ 2 * (Real.exp (-k*t) * (a*v))) :
    m ≤ Real.sqrt (2*v) * a^((1:ℝ)/2) * Real.exp (-(k/2)*t) := by
  rw [← Real.sqrt_eq_rpow]
  have he : (Real.exp (-(k/2)*t))^2 = Real.exp (-k*t) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt ha,he]
  exact h.trans_eq (by ring)

end StationaryStates.Common
