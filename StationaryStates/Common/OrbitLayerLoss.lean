import StationaryStates.Common.OrbitGibbsLog
import StationaryStates.Common.UcpFluxNorm

/-! The two upper bounds on the loss of a positive observable,
expressed on the observable side of a single finite-volume term. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ}

def FiniteLayerLoss (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (cB cA : ℝ) : Prop :=
  ∀ (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ), x ∈ D →
    ∀ ρ : Density (Config D q), ρ.mat.PosDef →
      ∀ Y : LocalObs D q, Y.PosSemidef →
      -(ρ.mat * T D D x Y).trace.re ≤
        min (cB * hsNorm (Y * CFC.sqrt ρ.mat) * Real.sqrt (nestedEntropy T β Φ D ρ x))
          (cA * hsNorm (Y * CFC.sqrt ρ.mat))

theorem FiniteLayerLoss.mono {T : FiniteSystem d q} {β : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q} {cB cA dB dA : ℝ}
    (h : FiniteLayerLoss T β Φ cB cA) (hb : cB ≤ dB) (ha : cA ≤ dA) :
    FiniteLayerLoss T β Φ dB dA := by
  intro D x hx ρ hρ Y hy
  exact (h D x hx ρ hρ Y hy).trans (min_le_min
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (hsNorm_nonneg _))
      (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right ha (hsNorm_nonneg _)))

end StationaryStates.Common
