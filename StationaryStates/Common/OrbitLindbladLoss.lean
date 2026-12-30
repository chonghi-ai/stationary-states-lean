import StationaryStates.Common.OrbitNestedRate

/-! B Section 6. The constants in the Lindblad estimates only depend on
the couplings at the origin and the kernels, not the working volume. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hf : SiteTranslates F)
    (hF : ∀ x a, (F x a).IsHermitian) (θ : ℝ) (hθ : 0 ≤ θ)
    {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    (ρ : Density (Config D q)) (hρ : ρ.mat.PosDef)

include hf

theorem outerSpin_pi_norm :
    ‖outerSpin F hx‖ = ‖F 0‖ := by
  have h (a : α) : ‖outerSpin F hx a‖ = ‖F 0 a‖ := by
    rw [outerSpin,regionEmbed_norm _ (NeZero.pos q),hf x a,siteTransport_norm]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    (h a).trans_le (norm_le_pi_norm _ a))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
      (h a).symm.trans_le (norm_le_pi_norm _ a))

theorem outerSpin_flux : fluxConstant β κ (outerSpin F hx) = fluxConstant β κ (F 0) := by
  unfold fluxConstant fluxJumpBound
  rw [outerSpin_pi_norm F hf hx]

include hβ hF

include hx hρ in
theorem lindblad_nested_small :
    let H := boxHamiltonian D q Φ
    let hH := boxHamiltonian_hermitian D q Φ hΦ
    matrixTraceNorm (timePreGen β κ hκ H hH (outerSpin F hx) ρ.mat) ≤
      2 * fluxConstant β κ (F 0) *
        Real.sqrt (nestedEntropy (lindbladSystem q β κ hκ Φ hΦ F) β Φ D ρ x) := by
  rw [lindblad_nested_eq β κ hκ Φ hΦ F hx ρ,← outerSpin_flux β κ F hf hx]
  exact timePreGen_trace_norm β κ hβ hκ _ _ _ (fun a => regionEmbed_hermitian _ q _ (hF x a))
    ρ hρ

theorem lindblad_layer_loss :
    FiniteLayerLoss (lindbladSystem q β κ hκ Φ hΦ F) β Φ
      (fluxConstant β κ (F 0)) (2 * (kernelMass (kKernel β) *
        jumpBudget β κ (∑ a, ‖F 0 a‖^2))) := by
  intro D x hx ρ hρ Y hy
  let H := boxHamiltonian D q Φ
  let hH := boxHamiltonian_hermitian D q Φ hΦ
  let S := outerSpin F hx
  have hs : ∀ a, (S a).IsHermitian := fun a => regionEmbed_hermitian _ q _ (hF x a)
  obtain ⟨hu,hv⟩ := proposition44 β κ hβ hκ H hH S hs ρ hρ Y hy
  have hk := boxK_norm_le β κ hκ H hH S _ (outerSpin_square F (NeZero.pos q) _ hf.squareBound hx)
  rw [site_lindblad_self β κ hκ Φ hΦ F hx,← timeGen_dual β κ hκ H hH S,
    Matrix.trace_mul_comm _ Y,lindblad_nested_eq β κ hκ Φ hΦ F hx ρ,← outerSpin_flux β κ F hf hx]
  exact le_min (neg_le.mp hu) ((neg_le.mp hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk zero_le_two) (hsNorm_nonneg _)))

end StationaryStates.Common
