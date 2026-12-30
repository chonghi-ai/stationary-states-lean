import StationaryStates.Common.UcpDlrIsing
import StationaryStates.Common.IsingFinite

/-! The Pauli X,Z example and the distinction between coinciding and
distinct classical phases. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
variable {β κ J θ : ℝ} {plus minus : DlrLaw} {ν : QuasiLocal 2 2 →L[ℂ] ℂ}

theorem dlrBlend_injective (hne : plus ≠ minus) :
    Function.Injective (fun a => dlrBlend a plus minus) := by
  intro a b hab
  by_contra hn
  refine hne (funext fun Y => funext fun σ => ?_)
  have h := congrFun (congrFun hab Y) σ
  change a * plus Y σ + (1-a) * minus Y σ = b * plus Y σ + (1-b) * minus Y σ at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a-b) * (plus Y σ-minus Y σ) = 0 by linarith only [h])).resolve_left (sub_ne_zero.mpr hn))

theorem IsingSegment.unique_weight (hs : IsingSegment plus minus ν) (hν : QuasiState ν)
    (hne : plus ≠ minus) :
    ∃! a, a ∈ Set.Icc (0:ℝ) 1 ∧ DlrRepresents (dlrBlend a plus minus) ν := by
  obtain ⟨a,ha,hr⟩ := hs
  exact ⟨a,⟨ha,hr⟩,fun _ hb => dlrBlend_injective hne
    ((hb.2.law hν).symm.trans (hr.law hν))⟩

theorem ising_pauli_stationary (hβ : 0 < β) (hκ : 0 < κ) (hθ : 0 < θ)
    (hah : AizenmanHiguchi β J plus minus) (ω : QuasiLocal 2 2 →L[ℂ] ℂ) :
    (QuasiStationary (isingSystem β κ J hκ) ω ↔ IsingSegment plus minus ω) ∧
    (QuasiStationary (clockSystem 2 β κ hκ (isingInteraction J) (isingInteraction_hermitian J)
      isingCouplings θ) ω ↔ IsingSegment plus minus ω) :=
  corollaryB23 β κ J hβ hκ isingCouplings isingCouplings_translates isingCouplings_hermitian
    isingCouplings_generate θ hθ hah ω

end StationaryStates.Common
