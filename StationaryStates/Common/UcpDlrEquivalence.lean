import StationaryStates.Common.UcpDlrDensity
import StationaryStates.Common.UcpDlrLift

/-! B Corollary 2.3, the KMS/DLR correspondence. This part does not
use classical phase classification. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
variable {β J : ℝ} {ν : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}

theorem DlrRepresents.exchange_iff (h : DlrRepresents p ν) (hν : QuasiState ν) :
    DlrExchange β J ν ↔ IsingDLR β J p := by
  rw [dlr_matrix_exchange_iff hν,dlr_ratios_iff]
  simp only [(dlrRepresents_iff hν).mp h]
  rfl

theorem DlrRepresents.kms (h : DlrRepresents p ν) (hν : QuasiState ν)
    (hp : IsingDLR β J p) :
    EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν :=
  ((h.exchange_iff hν).mpr hp).entire hν

theorem EntireKMS.isingDLR
    (hk : EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν) :
    IsingDLR β J (dlrLawOf hk.1) :=
  ((hk.dlrExchange.represents hk.1).exchange_iff hk.1).mp hk.dlrExchange

theorem ising_entireKMS_iff :
    EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν ↔
      QuasiState ν ∧ ∃ p, DlrProbability p ∧ IsingDLR β J p ∧ DlrRepresents p ν := by
  constructor
  · intro hk
    exact ⟨hk.1,dlrLawOf hk.1,dlrLawOf_probability hk.1,hk.isingDLR,
      hk.dlrExchange.represents hk.1⟩
  · rintro ⟨hs,_,_,hp,hr⟩
    exact hr.kms hs hp

theorem IsingDLR.diagonal_lift (hp : IsingDLR β J p) (hs : DlrProbability p) :
    ∃! ν, EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν ∧
      DlrRepresents p ν := by
  obtain ⟨ν,hν,hr⟩ := hs.lift.exists
  exact ⟨ν,⟨hr.kms hν hp,hr⟩,fun _ hw => hw.2.unique hr⟩

end StationaryStates.Common
