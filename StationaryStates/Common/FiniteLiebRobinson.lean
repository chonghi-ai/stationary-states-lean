import StationaryStates.Batch42

/-! The finite part of (LR′) in B, lines 639–659. Only Hamiltonian evolutions
occur in the input. A third ambient region is obtained by isometric embedding. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)

/-- The distance threshold concerns just the newly added sites. -/
def FiniteLR (C μ v : ℝ) : Prop :=
  ∀ {X D D' : Finset (Fin d → ℤ)}, X.Nonempty → ∀ (hX : X ⊆ D) (h : D ⊆ D') (i : ℕ),
    (∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) →
    ∀ (t : ℝ) (A : LocalObs X q),
    let P := regionEmbed (hX.trans h) q A
    ‖boxEvolution (boxHamiltonian D' q Φ) t P -
      boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t P‖ ≤
      C * (X.card:ℝ) * ‖A‖ * Real.exp (μ * (v * |t| - i))

theorem finiteLR_outer {C μ v : ℝ} (hq : 1 ≤ q) (hl : FiniteLR Φ C μ v)
    {X Y D D' : Finset (Fin d → ℤ)} (hne : X.Nonempty) (hX : X ⊆ D)
    (h : D ⊆ D') (g : D' ⊆ Y) (i : ℕ)
    (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) (t : ℝ) (A : LocalObs X q) :
    let P := regionEmbed ((hX.trans h).trans g) q A
    ‖boxEvolution (regionEmbed g q (boxHamiltonian D' q Φ)) t P -
      boxEvolution (regionEmbed (h.trans g) q (boxHamiltonian D q Φ)) t P‖ ≤
      C * (X.card:ℝ) * ‖P‖ * Real.exp (μ * (v * |t| - i)) := by
  have hu := hl hne hX h i hz t A
  dsimp only at hu ⊢
  rw [regionEmbed_norm _ hq]
  rw [← regionEmbed_norm g hq, map_sub, regionEmbed_evolution, regionEmbed_evolution,
    regionEmbed_trans, regionEmbed_trans] at hu
  exact hu

theorem reduce_lr_exponent {y C n m a μ : ℝ} (hC : 0 < C)
    (hn : 1 ≤ n) (hm : 0 ≤ m) (ha : 0 < a) (haμ : a ≤ μ)
    (x : ℝ) (h1 : y ≤ 2*m) (h2 : y ≤ C*n*m*Real.exp (μ*x)) :
    y ≤ (C+2)*n*m*Real.exp (a*x) := by
  rcases le_total 0 x with hx | hx
  · have hl : 2 ≤ (C+2)*n := le_trans (by linarith : 2 ≤ C+2)
      (le_mul_of_one_le_right (by positivity) hn)
    exact h1.trans ((mul_le_mul_of_nonneg_right hl hm).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))
  · have hn' := zero_le_one.trans hn
    exact h2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+2) hn') hm)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right haμ hx))
      (Real.exp_pos _).le (by positivity))

theorem finiteLR_tilt (hΦ : ∀ Z, (Φ Z).IsHermitian) {C μ v a : ℝ}
    (hq : 1 ≤ q) (hC : 0 < C) (ha : 0 < a) (haμ : a ≤ μ) (hl : FiniteLR Φ C μ v)
    {X Y D D' : Finset (Fin d → ℤ)} (hne : X.Nonempty) (hX : X ⊆ D)
    (h : D ⊆ D') (g : D' ⊆ Y) (i : ℕ)
    (hz : ∀ z ∈ D' \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) (A : LocalObs X q) (t : ℝ) :
    let P := regionEmbed ((hX.trans h).trans g) q A
    ‖boxEvolution (regionEmbed g q (boxHamiltonian D' q Φ)) t P -
      boxEvolution (regionEmbed (h.trans g) q (boxHamiltonian D q Φ)) t P‖ ≤
      ((C+2) * (X.card:ℝ) * Real.exp (-a * i)) * Real.exp (a*v*|t|) * ‖P‖ := by
  let P := regionEmbed ((hX.trans h).trans g) q A
  have hth := finiteLR_outer Φ hq hl hne hX h g i hz t A
  have hcard : 1 ≤ (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  dsimp only at hth ⊢
  refine (reduce_lr_exponent hC hcard (norm_nonneg P) ha haμ _ ?_ hth).trans_eq ?_
  · refine (norm_sub_le _ _).trans_eq ?_
    rw [boxEvolution_norm _ (regionEmbed_hermitian g q _ (boxHamiltonian_hermitian D' q Φ hΦ)),
      boxEvolution_norm _ (regionEmbed_hermitian (h.trans g) q _ (boxHamiltonian_hermitian D q Φ hΦ)),
      two_mul]
  · rw [show a * (v * |t| - (i:ℝ)) = -a * i + a*v*|t| by ring, Real.exp_add]
    dsimp [P]
    ring

end StationaryStates.Common
