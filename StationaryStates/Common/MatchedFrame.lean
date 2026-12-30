import StationaryStates.Common.MatchedRange

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α] [DecidableEq α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

def ChainBasis (F : (x : Fin d → ℤ) → α → LocalObs {x} q) : Prop :=
  Fintype.card α = q^2 - 1 ∧ (∀ i, (F 0 i).IsHermitian) ∧
  (∀ i, (F 0 i).trace = 0) ∧
  ∀ i j, (F 0 i * F 0 j).trace = if i = j then (q:ℂ) else 0

def NormalizedCouplings (F : (x : Fin d → ℤ) → α → LocalObs {x} q) : Prop :=
  Fintype.card α = q^2 - 1 ∧ (∀ x i, (F x i).IsHermitian) ∧
  (∀ x i, (F x i).trace = 0) ∧
  ∀ x i j, (F x i * F x j).trace = if i = j then (q:ℂ)⁻¹ else 0

omit [NeZero q] in
include hf in
theorem ChainBasis.hermitian (h : ChainBasis F) (x : Fin d → ℤ) (i : α) :
    (F x i).IsHermitian := by
  rw [IsHermitian,hf x i, ← Matrix.star_eq_conjTranspose,← map_star,
    Matrix.star_eq_conjTranspose,(h.2.1 i).eq]

include hf in
theorem ChainBasis.normalized (h : ChainBasis F) :
    NormalizedCouplings (fun x i => (q:ℂ)⁻¹ • F x i) := by
  refine ⟨h.1,fun x i => ?_,fun x i => ?_,fun x i j => ?_⟩
  · rw [IsHermitian,conjTranspose_smul,(h.hermitian F hf x i).eq]
    simp
  · rw [trace_smul,hf x i,siteTransport,trace_fromCoords,h.2.2.1,smul_zero]
  · apply litGGW_trace q (NeZero.pos q) (F x) _ i j
    intro a b
    rw [hf x a,hf x b,← map_mul,siteTransport,trace_fromCoords,h.2.2.2]

end StationaryStates.Common
