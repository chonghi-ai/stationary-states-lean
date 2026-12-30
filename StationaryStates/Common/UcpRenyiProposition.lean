import StationaryStates.Common.UcpRenyiClock
import StationaryStates.Common.UcpRenyiDecay
import StationaryStates.Common.UcpRenyiVolume
import StationaryStates.Common.UcpRenyiStrength

/-! B v4 Proposition 8.7, L1862–1905. Transfer the assumed Lindblad
order-two contraction on this very box to both clock estimates. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Λ : Finset (Fin d → ℤ)) (β κ : ℝ) (hβ : 0 ≤ β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (h0 : Φ ∅ = 0) {R : ℕ} (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hF : ∀ x i, (F x i).IsHermitian)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ) (k : ℝ)

include hβ h0 hr htr hF hf hθ in
theorem proposition87 :
    let H := boxHamiltonian Λ q Φ
    let hH := boxHamiltonian_hermitian Λ q Φ hΦ
    let γ := boxGibbs β H hH
    let M := (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ (∑ i, ‖F 0 i‖^2)
    let a := (1 - Real.exp (-θ * M)) / M
    let D := (Λ.card : ℝ) * (Real.log q + 2*β*originInteractionNorm Φ)
    let L := lindbladPreSum (Finset.Subset.refl Λ) q β κ hκ H hH (fun x => F x.val)
    let G := clockPreSum (Finset.Subset.refl Λ) q β κ hκ H hH (fun x => F x.val) θ
    (∀ (ρ : Density (Config Λ q)) (t : ℝ), 0 ≤ t →
      renyiTwo γ (opExp t L ρ.mat) ≤ Real.exp (-k*t) * renyiTwo γ ρ.mat) →
    ∀ (ρ : Density (Config Λ q)) (t : ℝ), 0 ≤ t →
      renyiTwo γ (opExp t G ρ.mat) ≤ Real.exp (-(a*k)*t) * renyiTwo γ ρ.mat ∧
      matrixTraceNorm (opExp t G ρ.mat - γ.mat) ≤
        2 * Real.sqrt D * Real.exp (-(a*k)*t/2) := by
  intro H hH γ M a D L G hc ρ t ht
  let S := fun x : ↥Λ => F x.val
  let h := Finset.Subset.refl Λ
  have hS := fun x : ↥Λ => hF x.val
  have hu : RenyiContraction γ G (a*k) := clockSum_renyi_contraction h q β κ hκ H hH S θ hθ
    hS _ hf.squareBound.nonneg (fun x => hf.squareBound x.val) k hc
  have hb := hu ρ t ht
  refine ⟨hb, ?_⟩
  have hv : renyiTwo γ ρ.mat ≤ D := renyiTwo_volume_bound β Λ hβ Φ hΦ h0
    (originInteractionNorm_strength Φ hr htr) ρ
  obtain ⟨σ,hσ⟩ := clockPreSum_density h q β κ hκ H hH S θ hθ ht ρ
  change σ.mat = opExp t G ρ.mat at hσ
  rw [← hσ] at hb ⊢
  exact renyiTwo_trace_decay γ (boxGibbs_faithful β H hH) σ D (a*k) t
    (hb.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le))

end StationaryStates.Common
