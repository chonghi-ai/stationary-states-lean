import StationaryStates.Common.EntropyKernels

/-! A §5. Entropy production in a predual direction, expressed with
the logarithmic difference X. The sandwich identity converts it to a Dirichlet
form at the inverse KMS sandwich of the input. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def entropyProduction (P : Obs ι →ₗ[ℂ] Obs ι) (σ : Density ι) (X : Obs ι) : ℝ :=
  -(P σ.mat * X).trace.re

theorem entropyProduction_kms (L P : Obs ι →ₗ[ℂ] Obs ι) (γ σ : Density ι)
    (hs : ∀ N, P (CFC.sqrt γ.mat * N * CFC.sqrt γ.mat) =
      CFC.sqrt γ.mat * L N * CFC.sqrt γ.mat)
    (X : Obs ι) (hX : X.IsHermitian) (N : Obs ι)
    (hN : CFC.sqrt γ.mat * N * CFC.sqrt γ.mat = σ.mat) :
    entropyProduction P σ X = -(kmsForm γ X (L N)).re := by
  rw [entropyProduction, ← hN, hs, kmsForm, hX.eq, Matrix.trace_mul_comm]

omit [DecidableEq ι] in
theorem entropyProduction_dual (L P : Obs ι →ₗ[ℂ] Obs ι) (hd : IsTraceDual L P)
    (σ : Density ι) (X : Obs ι) :
    entropyProduction P σ X = -(σ.mat * L X).trace.re := by
  rw [entropyProduction, hd]

end StationaryStates.Common
