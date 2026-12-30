import StationaryStates.Common.OperatorExp
import StationaryStates.Common.ClockPowers

/-! Transport the series through real-linear maps on the matrix algebra.
In particular all coefficients are real in the conjugate-linear slot. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Elementwise MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (θ : ℝ) (L P : Obs ι →ₗ[ℂ] Obs ι)

theorem opExp_dual (h : IsTraceDual L P) : IsTraceDual (opExp θ L) (opExp θ P) := by
  intro ρ A
  let f := ((Matrix.traceLinearMap ι ℝ ℂ).comp (LinearMap.mulRight ℝ A)).toContinuousLinearMap
  let g := ((Matrix.traceLinearMap ι ℝ ℂ).comp (LinearMap.mulLeft ℝ ρ)).toContinuousLinearMap
  have hf := f.hasSum (opExp_hasSum θ P ρ)
  have hg := g.hasSum (opExp_hasSum θ L A)
  refine hf.unique (hg.congr_fun ?_)
  intro n
  rw [map_smul, map_smul]
  exact congrArg (fun z : ℂ => ((n.factorial : ℝ)⁻¹ * θ ^ n) • z)
    (clock_pow_dual L P h n ρ A)

theorem opExp_sandwich (Q : Obs ι) (h : ∀ X, P (Q * X * Q) = Q * L X * Q) (X : Obs ι) :
    opExp θ P (Q * X * Q) = Q * opExp θ L X * Q := by
  let f := ((LinearMap.mulRight ℝ Q).comp (LinearMap.mulLeft ℝ Q)).toContinuousLinearMap
  have hf := f.hasSum (opExp_hasSum θ L X)
  refine (opExp_hasSum θ P _).unique (hf.congr_fun ?_)
  intro n
  rw [map_smul, clock_pow_sandwich L P Q h n X]
  rfl

theorem opExp_kms (γ : Density ι) (h : IsKMSAdjoint γ L L) :
    IsKMSAdjoint γ (opExp θ L) (opExp θ L) := by
  intro A B
  let Q := CFC.sqrt γ.mat
  let t := (LinearMap.mulRight ℝ Q).comp (LinearMap.mulLeft ℝ Q)
  let f := fun X : Obs ι => ((Matrix.traceLinearMap ι ℝ ℂ).comp
    ((LinearMap.mulLeft ℝ Xᴴ).comp t)).toContinuousLinearMap
  have ha := (f A).hasSum (opExp_hasSum θ L B)
  have hb := ((f B).hasSum (opExp_hasSum θ L A)).star
  rw [← kmsForm_conj γ B]
  refine ha.unique (hb.congr_fun ?_)
  intro n
  rw [map_smul, map_smul, star_smul, star_trivial]
  exact congrArg (fun z : ℂ => ((n.factorial : ℝ)⁻¹ * θ ^ n) • z)
    ((clock_pow_kms L γ h n A B).trans (kmsForm_conj γ B _).symm)

end StationaryStates.Common
