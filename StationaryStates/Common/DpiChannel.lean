import StationaryStates.Common.DpiMonotone

/-! Schwarz from two-positivity, and the two forms of data processing
needed for a finite update and a regional marginal. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsCP.schwarz {L : Obs ι →ₗ[ℂ] Obs ι} (hcp : IsCP L) (h1 : L 1 = 1) (X : Obs ι) :
    (L X)ᴴ * L X ≤ L (Xᴴ * X) := by
  letI : Invertible (1 : Obs ι) := invertibleOne
  have hp : (fromBlocks 1 X Xᴴ (Xᴴ * X)).PosSemidef := by
    rw [Matrix.PosDef.fromBlocks₁₁ X _ Matrix.PosDef.one, inv_one, Matrix.mul_one, ← Matrix.le_iff]
  have h := hcp.two _ _ _ _ hp
  rwa [h1, ← hcp.adjoint, Matrix.PosDef.fromBlocks₁₁ _ _ Matrix.PosDef.one, inv_one,
    Matrix.mul_one, ← Matrix.le_iff] at h

theorem relativeEntropy_channel (σ γ ρ η : Density ι) (L P : Obs ι →ₗ[ℂ] Obs ι)
    (hd : IsTraceDual L P) (hcp : IsCP L) (h1 : L 1 = 1)
    (hp : ρ.mat = P σ.mat) (hq : η.mat = P γ.mat)
    (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef) (hρ : ρ.mat.PosDef) (hη : η.mat.PosDef) :
    relativeEntropy ρ η ≤ relativeEntropy σ γ :=
  relativeEntropy_dpi σ γ ρ η L (fun A => by rw [hp, hd]) (fun A => by rw [hq, hd])
    hcp.adjoint (hcp.schwarz h1) hσ hγ hρ hη

theorem relativeEntropy_restrict {S : Type} [DecidableEq S] {D Y : Finset S} {q : ℕ}
    (h : D ⊆ Y) (σ γ : Density (Config Y q)) (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef)
    (hρ : (restrictState h σ).mat.PosDef) (hη : (restrictState h γ).mat.PosDef) :
    relativeEntropy (restrictState h σ) (restrictState h γ) ≤ relativeEntropy σ γ := by
  let j := regionEmbed h q
  have hj (A : LocalObs D q) : (j A)ᴴ = j Aᴴ := (map_star j A).symm
  exact relativeEntropy_dpi σ γ _ _ j (fun A => (restrictState_pairing h σ A).symm)
    (fun A => (restrictState_pairing h γ A).symm) hj
    (fun A => by rw [hj, map_mul]) hσ hγ hρ hη

end StationaryStates.Common
