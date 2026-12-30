import StationaryStates.Common.UcpDlrRatios

/-! A functional represents a classical law if its values on all local
observables are exactly the expectations of their diagonal entries. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def DlrRepresents (p : DlrLaw) (ν : QuasiLocal 2 2 →L[ℂ] ℂ) : Prop :=
  ∀ Y (A : LocalObs Y 2), ν (regionToAmbient (quasiInclusion 2 2) Y A) =
    ∑ σ, (p Y σ : ℂ) * A σ σ

variable {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}

theorem dlrDiagonal_pair (p : DlrLaw) (Y : Finset (Fin 2 → ℤ)) (A : LocalObs Y 2) :
    (dlrDiagonal p Y * A).trace = ∑ σ, (p Y σ : ℂ) * A σ σ := by
  simp only [dlrDiagonal,Matrix.trace,diag_apply,diagonal_mul]

theorem dlrRepresents_iff (hν : QuasiState ν) :
    DlrRepresents p ν ↔ ∀ Y, (hν.density Y).mat = dlrDiagonal p Y := by
  constructor
  · intro h Y
    refine eq_of_trace_tests fun A => ?_
    rw [hν.density_pair,h Y A,dlrDiagonal_pair]
  · intro h Y A
    rw [← hν.density_pair,h,dlrDiagonal_pair]

theorem DlrRepresents.law (h : DlrRepresents p ν) (hν : QuasiState ν) : dlrLawOf hν = p := by
  funext Y σ
  rw [dlrLawOf,(dlrRepresents_iff hν).mp h Y,dlrDiagonal,diagonal_apply_eq,Complex.ofReal_re]

theorem DlrRepresents.unique (h : DlrRepresents p ν) (g : DlrRepresents p ω) : ν = ω := by
  have he : Set.EqOn ν ω (⋃ n : ℕ, Set.range (quasiInclusion 2 2 n)) := by
    intro B hB
    obtain ⟨n,A,rfl⟩ := Set.mem_iUnion.mp hB
    rw [← regionToAmbient_box _ quasiInclusion_comp n A,h _ A,g _ A]
  exact ContinuousLinearMap.ext fun B => he.closure ν.continuous ω.continuous
    (quasiInclusion_dense 2 2 B)

end StationaryStates.Common
