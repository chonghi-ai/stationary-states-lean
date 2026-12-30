import StationaryStates.Common.OrbitLocalKMS
import StationaryStates.Common.OrbitEntropyRate

/-! The finite Lindblad system dissipates relative entropy. The squared
trace test is bounded by the production at that site alone. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (θ : ℝ) (hθ : 0 ≤ θ)

include hβ hF

theorem lindblad_dissipation :
    BoxDissipation (lindbladSystem q β κ hκ Φ hΦ F) (gibbsBoxes β Φ hΦ) := by
  intro n Y x hx
  rw [lindbladSystem_self β κ hκ Φ hΦ F hx]
  let S := outerSpin F hx
  have hs : ∀ a, (S a).IsHermitian := fun a =>
    regionEmbed_hermitian _ q _ (hF x a)
  refine ⟨⟨_,boxGen_dual _ _ _ _ _,boxPreGen_stationary _ _ _ _ _ hs⟩,fun σ hσ => ?_⟩
  rw [observableRate_dual _ _ (boxGen_dual _ _ _ _ _),← timePreGen_eq_boxPreGen β κ hκ]
  exact timeEntropy_nonneg β κ hβ hκ _ _ S hs σ hσ

theorem lindblad_trace_sq {Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Y)
    (a : α) (r : ℝ) (B : LocalObs Y q) (σ : Density (Config Y q)) (hσ : σ.mat.PosDef) :
    let H := boxHamiltonian Y q Φ
    let hH := boxHamiltonian_hermitian Y q Φ hΦ
    let S := outerSpin F hx
    ‖(σ.mat * (B * boxAverage H (defectKernel β κ r) (S a) -
      boxAverage H (defectKernel (-β) κ r) (S a) * B)).trace‖^2 ≤
      (2 * defectConstant β r * ‖B‖)^2 * observableRate
        (lindbladSystem q β κ hκ Φ hΦ F Y Y x) σ (boxGibbs β H hH) := by
  intro H hH S
  have hs : ∀ b, (S b).IsHermitian := fun b => regionEmbed_hermitian _ q _ (hF x b)
  have he : 0 ≤ boxEntropyProduction β κ H hH S σ := by
    rw [boxEntropyProduction, ← timePreGen_eq_boxPreGen β κ hκ]
    exact timeEntropy_nonneg β κ hβ hκ H hH S hs σ hσ
  have h := (outerSpin_half β κ hβ hκ Φ hΦ F hF Y x hx).trace_test hκ σ hσ a (hs a) r B
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [lindbladSystem_self β κ hκ Φ hΦ F hx,
    observableRate_dual _ _ (boxGen_dual _ _ _ _ _),mul_pow,mul_pow,Real.sq_sqrt he]
  unfold boxEntropyProduction
  ring

end StationaryStates.Common
