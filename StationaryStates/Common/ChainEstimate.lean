import StationaryStates.Common.ChainNormalize

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
variable {q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin 1 → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin 1 → ℤ) → α → LocalObs {x} q)

def OpenChainDecay (b k : ℝ) (N : ℕ) (H : LocalObs (latticeBox 1 N) q) : Prop :=
  ∀ (hH : H.IsHermitian) (γ : Density (Config (latticeBox 1 N) q)),
    γ.mat = thermalDensity b H →
    ∀ G : LocalObs (latticeBox 1 N) q →ₗ[ℂ] LocalObs (latticeBox 1 N) q,
      (∀ ρ, G ρ = litPreGen b H hH.eigenvalues hH.eigenvectorUnitary
        (litInputs (latticeBox 1 N) q (fun x => F x.val)) ρ) →
      ∀ ρ : Density (Config (latticeBox 1 N) q), ∀ t : ℝ, 0 ≤ t →
        renyiTwo γ (opExp t G ρ.mat) ≤ Real.exp (-k*t) * renyiTwo γ ρ.mat

theorem scaledChain_decay (J : ℝ) (hJ : 0 < J) (k : ℝ)
    (hdec : ∀ N : ℕ, 1 ≤ N → OpenChainDecay F (Real.sqrt 8 * J) k N
      (J⁻¹ • boxHamiltonian (latticeBox 1 N) q Φ)) :
    BoxRenyiDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k := by
  intro N hN
  have hh := boxHamiltonian_hermitian (latticeBox 1 N) q Φ hΦ
  refine hdec N hN (scaledChain_hermitian J _ hh) (gibbsBoxes litBeta Φ hΦ N) ?_
    (gaussianBoxes Φ hΦ F N) ?_
  · exact (scaledChain_gibbs J hJ _).symm
  intro ρ
  exact (scaledChain_generator J hJ _ hh _ ρ).symm

end StationaryStates.Common
