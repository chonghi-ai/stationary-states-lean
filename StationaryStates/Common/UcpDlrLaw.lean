import StationaryStates.Common.OrbitMarginalLimit
import StationaryStates.Common.UcpDlrOrbit

/-! Classical cylinder probabilities. The DLR ratio compares configurations
that agree outside X. The region Y includes the one-step neighborhood of X,
so edges inside the exterior cancel from the difference of energies. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

abbrev DlrLaw := (Y : Finset (Fin 2 → ℤ)) → Config Y 2 → ℝ

def DlrProbability (p : DlrLaw) : Prop :=
  (∀ Y σ, 0 ≤ p Y σ) ∧ (∀ Y, ∑ σ, p Y σ = 1) ∧
  ∀ (X Y : Finset (Fin 2 → ℤ)) (h : X ⊆ Y) (σ : Config X 2),
    p X σ = ∑ η, p Y ((splitCfg h 2).symm (σ,η))

def IsingDLR (β J : ℝ) (p : DlrLaw) : Prop :=
  ∀ (X Y : Finset (Fin 2 → ℤ)), DlrCover 1 X Y →
    ∀ σ τ : Config Y 2, AgreeOff X σ τ →
      p Y σ = Real.exp (-β * (isingEnergy J Y σ - isingEnergy J Y τ)) * p Y τ

variable {ν : QuasiLocal 2 2 →L[ℂ] ℂ} (hν : QuasiState ν)

def dlrLawOf (hν : QuasiState ν) : DlrLaw := fun Y σ => ((hν.density Y).mat σ σ).re

theorem dlrLawOf_probability : DlrProbability (dlrLawOf hν) := by
  refine ⟨fun Y σ => (Complex.nonneg_iff.mp ((hν.density Y).positive.diag_nonneg)).1,
    fun Y => ?_,fun X Y h σ => ?_⟩
  · have he := congrArg Complex.re (hν.density Y).normalized
    simpa only [Matrix.trace,diag_apply,Complex.re_sum,Complex.one_re] using he
  · unfold dlrLawOf
    rw [← hν.density_restrict h]
    exact (congrArg Complex.re (partialTrace_apply h (hν.density Y).mat σ σ)).trans
      (Complex.re_sum _ _)

theorem dlrLawOf_diag (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    (hν.density Y).mat σ σ = (dlrLawOf hν Y σ : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp ((hν.density Y).positive.diag_nonneg)).2.symm

end StationaryStates.Common
