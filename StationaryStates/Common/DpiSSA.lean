import StationaryStates.Common.DpiChain

/-! B §6, equation (ssa). A channel acting on the inner factor
transports the exterior lift. The second inequality freezes the
reference, isolating the marginal relative-entropy correction. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {S : Type} [DecidableEq S] {D Y : Finset S} {q : ℕ} [NeZero q]
    (h : D ⊆ Y) (ρ : Density (Config D q))

    (σ : Density (Config Y q)) (ρ' : Density (Config D q)) (σ' : Density (Config Y q))
    (L P : LocalObs Y q →ₗ[ℂ] LocalObs Y q) (hd : IsTraceDual L P) (hc : IsCP L) (h1 : L 1 = 1)
    (hp : σ'.mat = P σ.mat) (hl : (dpiLift h ρ').mat = P (dpiLift h ρ).mat)
    (hm : restrictState h σ = ρ) (hm' : restrictState h σ' = ρ')
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) (hρ' : ρ'.mat.PosDef) (hσ' : σ'.mat.PosDef)

include hd hc h1 hp hl hm hm' hρ hσ hρ' hσ' in
theorem dpi_conditional_entropy :
    dpiEntropy ρ' - dpiEntropy ρ ≤ dpiEntropy σ' - dpiEntropy σ := by
  have hi := relativeEntropy_channel σ (dpiLift h ρ) σ' (dpiLift h ρ') L P hd hc h1
    hp hl hσ (dpiLift_posDef h ρ hρ) hσ' (dpiLift_posDef h ρ' hρ')
  linarith only [hi, dpiLift_entropy h ρ σ hm hρ, dpiLift_entropy h ρ' σ' hm' hρ']

include hd hc h1 hp hl hm' hρ hσ hρ' hσ' in
theorem dpi_frozen_reference :
    relativeEntropy σ' (dpiLift h ρ) - relativeEntropy ρ' ρ ≤
      relativeEntropy σ (dpiLift h ρ) := by
  rw [← dpiLift_chain h ρ ρ' σ' hm' hρ hρ', sub_sub_cancel]
  exact relativeEntropy_channel σ (dpiLift h ρ) σ' (dpiLift h ρ') L P hd hc h1
    hp hl hσ (dpiLift_posDef h ρ hρ) hσ' (dpiLift_posDef h ρ' hρ')

end StationaryStates.Common
