import StationaryStates.Common.NestedEnergy
import StationaryStates.Common.UcpFarSite

/-! The single-site boundary contribution in B Lemma 6.4. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]

def layerM (d ℓ : ℕ) (c₁ : ℝ) : ℝ := 2*c₁*(2*(ℓ:ℝ)+1)^d

def LayerBounds (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    (e : ℕ → ℝ) (c₁ cB cA : ℝ) : Prop :=
  ∀ (i ℓ n' : ℕ), i + 3*ℓ ≤ n' →
    ∀ x ∈ latticeBox d (i + 2*ℓ) \ latticeBox d i,
      let Λ := latticeBox d (i + ℓ)
      let Λ' := latticeBox d n'
      let X := cfc Real.log (hμ.density Λ).mat + β • boxHamiltonian Λ q Φ
      let E := nestedEntropy T β Φ Λ' (hμ.density Λ') x
      let I := quasiInclusion d q
      (μ (siteLimit I T x (regionToAmbient I Λ X))).re ≤
        min (cB * layerM d ℓ c₁ * Real.sqrt E) (cA * layerM d ℓ c₁) +
          3 * e (ℓ+1) * c₁ * Λ.card

end StationaryStates.Common
