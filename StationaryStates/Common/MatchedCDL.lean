import StationaryStates.Common.PauliFamily
import StationaryStates.Common.MatchedRange

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

def GraphRange (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (R₁ : ℕ) : Prop :=
  ∀ Z, Φ Z ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z, (∑ j, dist (y j) (x j)) ≤ (R₁ : ℝ)

omit [NeZero q] in
include hr in
theorem graphRange_of_range : GraphRange Φ (d*R) :=
  matched_graph_distance Φ R hr

/-- Only the order-one or order-two finite Gaussian estimate is supplied.
The parameter D is specialized below, separately for each cited case. -/
def CDLInput (d q p R₁ : ℕ) [NeZero q] (α : Type) [Fintype α]
    (b : ℝ) (chain : Bool) (D : BoxPredual d q → BoxEquilibrium d q → ℝ → Prop) : Prop :=
  1 ≤ d → 1 ≤ R₁ → 1 ≤ p → q = 2^p → 0 < b →
  ∀ (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian),
    Φ ∅ = 0 → GraphRange Φ R₁ →
    ∀ S : ℝ, 0 ≤ S → SiteStrength Φ S →
    ((chain = true ∧ d = 1 ∧ R₁ = 1) ∨ Real.sqrt 8 * S ≤ b) →
    ∀ F : (x : Fin d → ℤ) → α → LocalObs {x} q, PauliFamily p F →
      ∃ k : ℝ, 0 < k ∧ D (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k

variable {p R₁ : ℕ} {b : ℝ} (hp : 1 ≤ p) (hpauli : PauliFamily p F)
    (hR₁ : 1 ≤ R₁) (hr₁ : GraphRange Φ R₁) (hb : 0 < b)

include hd hr htr h0 hp hpauli hR₁ hr₁ hb in
theorem cdl_specialize {chain : Bool} {D : BoxPredual d q → BoxEquilibrium d q → ℝ → Prop}
    (hcase : (chain = true ∧ d = 1 ∧ R₁ = 1) ∨ Real.sqrt 8 * originInteractionNorm Φ ≤ b)
    (input : CDLInput d q p R₁ α b chain D) :
    ∃ k : ℝ, 0 < k ∧ D (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k :=
  input hd hR₁ hp hpauli.dimension hb Φ hΦ h0 hr₁ _ (originInteractionNorm_nonneg Φ)
    (originInteractionNorm_strength Φ hr htr) hcase F hpauli

end StationaryStates.Common
