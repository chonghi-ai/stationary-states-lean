import StationaryStates.Common.FiniteLiebRobinson
import StationaryStates.Common.TiltIntegral
import StationaryStates.Common.GaussTiltBounds

/-! Pointwise estimate for the genuine time-shifted jump in a common outer volume. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def jumpFactor (β κ C v a : ℝ) (i : ℕ) : ℝ :=
  ((C+2) * Real.exp (-a * i)) * tiltedMass (fKernel β κ) (a*v)

theorem jumpFactor_nonneg (β κ C v a : ℝ) (i : ℕ) (hC : 0 < C) :
    0 ≤ jumpFactor β κ C v a i :=
  mul_nonneg (by positivity) (tiltedMass_nonneg _ _)

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

def outerSpin {Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Y) (l : α) : LocalObs Y q :=
  regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F x l)

theorem outerSpin_square (hq : 1 ≤ q) (s₀ : ℝ) (hs : SiteSquareBound F s₀)
    {Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Y) :
    ∑ l, ‖outerSpin F hx l‖ ^ 2 ≤ s₀ := by
  simp only [outerSpin, regionEmbed_norm _ hq]
  exact hs x

def outerHam {Y D : Finset (Fin d → ℤ)} (h : D ⊆ Y) : LocalObs Y q :=
  regionEmbed h q (boxHamiltonian D q Φ)

include hΦ in
theorem outerHam_hermitian {Y D : Finset (Fin d → ℤ)} (h : D ⊆ Y) :
    (outerHam Φ h).IsHermitian :=
  regionEmbed_hermitian h q _ (boxHamiltonian_hermitian D q Φ hΦ)

variable {C μ v a : ℝ} (hq : 1 ≤ q) (hC : 0 < C)
    (hv : 0 < v) (ha : 0 < a) (haμ : a ≤ μ) (hl : FiniteLR Φ C μ v)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (i : ℕ) (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x)

include hκ hΦ hq hC hv ha haμ hl hz in
omit [Fintype α] in
theorem finiteLR_jump (l : α) (s : ℝ) :
    let A := outerSpin F (g (h hx)) l
    ‖boxJump β κ s (outerHam Φ g) A - boxJump β κ s (outerHam Φ (h.trans g)) A‖ ≤
      jumpFactor β κ C v a i * Real.exp (a*v*|s|) * ‖A‖ := by
  intro A
  apply boxJump_tilt_le β κ hκ _ _ (outerHam_hermitian Φ hΦ g)
    (outerHam_hermitian Φ hΦ (h.trans g)) A ((C+2) * Real.exp (-a * i)) (a*v)
    (by positivity) (by positivity) (fKernel_hasTilt β κ hκ _)
  intro t
  have hn : ∀ z ∈ D' \ D, ∀ y ∈ ({x} : Finset (Fin d → ℤ)), (i:ℝ) ≤ dist z y := by
    simpa using hz
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one, outerSpin, outerHam, A] using
    finiteLR_tilt Φ hΦ hq hC ha haμ hl (Finset.singleton_nonempty x)
      (Finset.singleton_subset_iff.mpr hx) h g i hn (F x l) t

end StationaryStates.Common
