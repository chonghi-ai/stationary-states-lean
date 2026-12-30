import StationaryStates.Common.OrbitEntropyRate
import StationaryStates.Common.OrbitIntegratedCost
import StationaryStates.Common.RelativeDerivative

/-! Relative-entropy balance for a finite semigroup, with no assumption
of reversibility. The derivative is determined by the observable rate. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (hd : IsTraceDual L P) (hg : GKForm L)
    (σ γ : Density ι)
    [Nonempty ι] (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef) (hp : P γ.mat = 0)

include hσ hγ hp

theorem gkDensity_entropy_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => relativeEntropy (gkDensity hd hg σ u) γ)
      (-(observableRate L (gkDensity hd hg σ t) γ)) (Set.Ici 0) t := by
  rw [observableRate_dual _ _ hd,entropyProduction,neg_neg]
  exact relativeEntropy_hasDerivWithinAt _ γ
    (fun _ hu => gkDensity_posDef hd hg σ γ hσ hγ hp hu) t ht _ (gkDensity_deriv hd hg σ ht)

theorem gkDensity_entropy_le
    (hr : ∀ ρ : Density ι, ρ.mat.PosDef → 0 ≤ observableRate L ρ γ)
    {t : ℝ} (ht : 0 ≤ t) :
    relativeEntropy (gkDensity hd hg σ t) γ ≤ relativeEntropy σ γ := by
  have h := antitone_on_time (E := fun u => -observableRate L (gkDensity hd hg σ u) γ)
    ht (fun _ hu => gkDensity_entropy_deriv hd hg σ γ hσ hγ hp hu.1)
    (fun _ hu => neg_nonpos.mpr (hr _ (gkDensity_posDef hd hg σ γ hσ hγ hp hu.1)))
  simpa only [relativeEntropy,gkDensity_zero] using h

end StationaryStates.Common
