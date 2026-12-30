import StationaryStates.Common.DirichletBase
import StationaryStates.Common.UcpEntropy

/-! A Sections 8–9. The relative entropy and the change in entropy
for a single clock update, with an explicit remainder. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def relativeEntropy (σ γ : Density ι) : ℝ :=
  (σ.mat * entropyX σ.mat γ.mat).trace.re

theorem relativeEntropy_self (σ : Density ι) : relativeEntropy σ σ = 0 := by
  simp [relativeEntropy,entropyX]

theorem relativeEntropy_update (σ γ ρ : Density ι) (P : Obs ι →ₗ[ℂ] Obs ι)
    (hp : P σ.mat = ρ.mat) :
    entropyProduction (P - LinearMap.id) σ (entropyX σ.mat γ.mat) =
      relativeEntropy σ γ - relativeEntropy ρ γ + relativeEntropy ρ σ := by
  simp only [relativeEntropy, entropyProduction, entropyX, LinearMap.sub_apply, hp,
    LinearMap.id_apply, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

end StationaryStates.Common
