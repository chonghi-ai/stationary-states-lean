import StationaryStates.Common.UcpDlrLift

/-! A convex mixture of classical laws lifts to the same convex mixture
of diagonal states. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def dlrBlend (a : ℝ) (p r : DlrLaw) : DlrLaw := fun Y σ => a * p Y σ + (1-a) * r Y σ

variable {p r : DlrLaw} {a β J : ℝ} {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ}

theorem DlrProbability.blend (hp : DlrProbability p) (hr : DlrProbability r)
    (ha : a ∈ Set.Icc (0:ℝ) 1) : DlrProbability (dlrBlend a p r) := by
  refine ⟨fun Y σ => add_nonneg (mul_nonneg ha.1 (hp.1 Y σ))
    (mul_nonneg (sub_nonneg.mpr ha.2) (hr.1 Y σ)),fun Y => ?_,fun X Y h σ => ?_⟩
  · unfold dlrBlend
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2.1,hr.2.1]
    ring
  · unfold dlrBlend
    rw [hp.2.2 X Y h σ,hr.2.2 X Y h σ,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum]

theorem IsingDLR.blend (hp : IsingDLR β J p) (hr : IsingDLR β J r) (a : ℝ) :
    IsingDLR β J (dlrBlend a p r) := by
  intro X Y h σ τ he
  unfold dlrBlend
  rw [hp X Y h σ τ he,hr X Y h σ τ he]
  ring

theorem DlrRepresents.blend (hp : DlrRepresents p ν) (hr : DlrRepresents r ω) (a : ℝ) :
    DlrRepresents (dlrBlend a p r) ((a:ℂ) • ν + ((1-a:ℝ):ℂ) • ω) := by
  intro Y A
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    hp Y A,hr Y A,smul_eq_mul,smul_eq_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by
    rw [dlrBlend,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,add_mul,mul_assoc,mul_assoc]

end StationaryStates.Common
