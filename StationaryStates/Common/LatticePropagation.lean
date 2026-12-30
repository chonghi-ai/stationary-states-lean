import StationaryStates.Common.LatticeGeometry

/-! The conditional lattice estimates in one finite ambient matrix algebra. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

/-- Use the initial bound once. No cancellation of a norm or rate. -/
theorem absorb_near_card (C M₀ s : ℝ) (d m n k : ℕ) (hC : 0 ≤ C)
    (hM₀ : 0 ≤ M₀) (hs : 0 ≤ s) (hk : 1 ≤ k) (hn : n ≤ (4*m+1)^d) :
    C * n * (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ) ≤
      C * ((4 * (m : ℝ) + 1)^d * M₀ * s)^k / (k.factorial : ℝ) := by
  have hc : (n : ℝ) ≤ (4 * (m : ℝ) + 1)^d := by exact_mod_cast hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC) (by positivity))
    (pow_nonneg (mul_nonneg hM₀ hs) k)).trans_eq ?_
  rw [pow_mul, mul_assoc C, ← pow_succ', Nat.sub_add_cancel hk, mul_assoc C,
    mul_assoc ((4 * (m : ℝ) + 1)^d) M₀ s, mul_pow ((4 * (m : ℝ) + 1)^d) (M₀*s)]

variable {d q : ℕ} {X R Y : Finset (Fin d → ℤ)} {h : X ⊆ Y}
variable (I : Finset (Fin d → ℤ)) (m : ℕ) (hD : ∀ x : ↥I, ballSupport I m x ⊆ Y)
variable (T : ↥I → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}
variable (hT : ∀ x : ↥I, BoxSupported (hD x) (T x)) (hT1 : ∀ x : ↥I, T x 1 = 0)
variable (hR : R ⊆ Y) (B : LocalObs R q) (M₀ s : ℝ)
variable (hM₀ : 0 ≤ M₀) (hM : ∀ x : ↥I, ‖(T x).toContinuousLinearMap‖ ≤ M₀)
variable (hU : ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (∑ x : ↥I, T x) P‖ ≤ ‖P‖)
variable (hF : ∀ x : ↥I, ∀ t ∈ Set.Icc 0 s, ∀ P,
  ‖opExp t (farSum Finset.univ (ballSupport I m) T (ballSupport I m x)) P‖ ≤ ‖P‖)
variable (hQ : BoxSupported h Q) (h1 : Q 1 = 0) (hs : 0 ≤ s)
variable (hV : ∀ t ∈ Set.Icc 0 s, ∀ P, ‖opExp t (farSum Finset.univ (ballSupport I m) T X) P‖ ≤ ‖P‖)
variable (k : ℕ) (hk : 1 ≤ k)
variable (hsep : ∀ x ∈ X, ∀ y ∈ R, 2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) < dist x y)
include hD hT hT1 hM₀ hM hU hF hQ h1 hs hV hk hsep

/-- A L861 and B L1523. No containment of X in a ball is required. -/
theorem lattice_propagation :
    let A := regionEmbed hR q B
    let U := ∑ x : ↥I, T x
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ *
      (nearIndices Finset.univ (ballSupport I m) X).card *
      (4 * (m : ℝ) + 1)^(d*(k-1)) * (M₀*s)^k / (k.factorial : ℝ) := by
  intro A U
  have he := propagation_bound Finset.univ (ballSupport I m) hD T (fun x _ => hT x)
    (fun x _ => hT1 x) hR B M₀ ((4*m+1)^d) s hM₀ (fun x _ => hM x)
    (fun x _ => near_card_support I m x) hU (fun x _ => hF x) hQ h1 hs hV k hk
    (lattice_safe I m R X k hk hsep)
  rw [pow_mul]
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using he

/-- A L931–933 and B L1546–1552. Only the test support needs this containment. -/
theorem lattice_propagation_ball (y : Fin d → ℤ) (hX : X ⊆ latticeBall m y) :
    let A := regionEmbed hR q B
    let U := ∑ x : ↥I, T x
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ *
      ((4 * (m : ℝ) + 1)^d * M₀ * s)^k / (k.factorial : ℝ) := by
  intro A U
  have he := lattice_propagation I m hD T hT hT1 hR B M₀ s hM₀ hM hU hF hQ h1 hs hV k hk hsep
  exact he.trans (absorb_near_card _ M₀ s d m _ k
    (mul_nonneg (norm_nonneg Q.toContinuousLinearMap) (norm_nonneg A))
    hM₀ hs hk (near_card_le_double I m hX))

end StationaryStates.Common
