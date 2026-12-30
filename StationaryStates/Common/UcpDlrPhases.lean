import StationaryStates.Common.UcpDlrEquivalence
import StationaryStates.Common.UcpDlrMixture

/-! The external Aizenman-Higuchi input is solely a statement about
classical cylinder laws at the specified temperature and coupling.
No statement about observables, KMS states, or samplers is included. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def AizenmanHiguchi (β J : ℝ) (plus minus : DlrLaw) : Prop :=
  DlrProbability plus ∧ DlrProbability minus ∧ IsingDLR β J plus ∧ IsingDLR β J minus ∧
    ∀ p : DlrLaw, DlrProbability p → IsingDLR β J p →
      ∃ a ∈ Set.Icc (0:ℝ) 1, p = dlrBlend a plus minus

def IsingSegment (plus minus : DlrLaw) (ν : QuasiLocal 2 2 →L[ℂ] ℂ) : Prop :=
  ∃ a ∈ Set.Icc (0:ℝ) 1, DlrRepresents (dlrBlend a plus minus) ν

variable {β J : ℝ} {plus minus : DlrLaw} (h : AizenmanHiguchi β J plus minus)
    {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ}

include h in
theorem AizenmanHiguchi.phase_lift {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∃! ν, EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν ∧
      DlrRepresents (dlrBlend a plus minus) ν :=
  (h.2.2.1.blend h.2.2.2.1 a).diagonal_lift (h.1.blend h.2.1 ha)

include h in
theorem AizenmanHiguchi.kms_iff (ν : QuasiLocal 2 2 →L[ℂ] ℂ) :
    EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ν ↔
      IsingSegment plus minus ν := by
  constructor
  · intro hk
    obtain ⟨a,ha,he⟩ := h.2.2.2.2 _ (dlrLawOf_probability hk.1) hk.isingDLR
    exact ⟨a,ha,he ▸ hk.dlrExchange.represents hk.1⟩
  · rintro ⟨a,ha,hr⟩
    obtain ⟨ω,hw,hw'⟩ := (h.phase_lift ha).exists
    rw [hr.unique hw']
    exact hw

theorem isingSegment_iff_convex (hp : DlrRepresents plus ν) (hm : DlrRepresents minus ω)
    (σ : QuasiLocal 2 2 →L[ℂ] ℂ) :
    IsingSegment plus minus σ ↔
      ∃ a ∈ Set.Icc (0:ℝ) 1, σ = (a:ℂ) • ν + ((1-a:ℝ):ℂ) • ω := by
  constructor
  · rintro ⟨a,ha,hσ⟩
    exact ⟨a,ha,hσ.unique (hp.blend hm a)⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,hp.blend hm a⟩

theorem isingSegment_singleton (hp : DlrRepresents plus ν) :
    IsingSegment plus plus ω ↔ ω = ν := by
  have he (a : ℝ) : dlrBlend a plus plus = plus := by
    funext Y σ
    unfold dlrBlend
    ring
  constructor
  · rintro ⟨a,_,ha⟩
    rw [he] at ha
    exact ha.unique hp
  · intro h'
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    rw [he,h']
    exact hp

end StationaryStates.Common
