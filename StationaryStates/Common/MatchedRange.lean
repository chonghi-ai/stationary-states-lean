import StationaryStates.Common.MatchedTheorems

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

omit [NeZero q] in
include hr in
theorem matched_graph_distance (Z : Finset (Fin d → ℤ)) (hZ : Φ Z ≠ 0)
    (x : Fin d → ℤ) (hx : x ∈ Z) (y : Fin d → ℤ) (hy : y ∈ Z) :
    (∑ j, dist (y j) (x j)) ≤ ((d*R : ℕ):ℝ) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    (dist_le_pi_dist y x j).trans (hr Z hZ x hx y hy))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

omit [NeZero q] in
include hr htr in
theorem matched_strength :
    0 < max 1 (originInteractionNorm Φ) ∧ SiteStrength Φ (max 1 (originInteractionNorm Φ)) :=
  ⟨zero_lt_one.trans_le (le_max_left _ _),fun D x =>
    (originInteractionNorm_strength Φ hr htr D x).trans (le_max_right _ _)⟩

omit [NeZero q] in
include hr htr in
theorem matched_small {β₀ : ℝ} (h : Real.sqrt 8 * originInteractionNorm Φ ≤ β₀) :
    ∀ D x, litBeta * (∑ Z ∈ (D : Finset (Fin d → ℤ)).powerset,
      if x ∈ Z then ‖Φ Z‖ else 0) ≤ β₀ := by
  intro D x
  refine (mul_le_mul_of_nonneg_left (originInteractionNorm_strength Φ hr htr D x)
    litBeta_positive.le).trans ?_
  rwa [litBeta_eq]

end StationaryStates.Common
