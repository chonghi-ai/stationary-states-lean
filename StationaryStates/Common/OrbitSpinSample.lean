import StationaryStates.Common.OrbitSpinMeasure

/-! Finite-volume realizations, and uniqueness of a Borel probability
measure with prescribed cylinder probabilities. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

variable {p : DlrLaw} (hp : DlrProbability p)

def spinSample {p : DlrLaw} (hp : DlrProbability p) (Y : Finset (Fin 2 → ℤ)) : SpinMeasure :=
  ⟨∑ σ : Config Y 2, ENNReal.ofReal (p Y σ) • Measure.dirac (isingRead σ),by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 Y i),hp.2.1,ENNReal.ofReal_one]⟩

theorem spinSample_law (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    measureLaw (spinSample hp Y) Y σ = p Y σ := by
  unfold measureLaw
  change (∑ τ : Config Y 2, ENNReal.ofReal (p Y τ) • Measure.dirac (isingRead τ) :
      Measure IsingOmega).real (spinCylinderSet Y σ) = _
  rw [Measure.real,Measure.finset_sum_apply]
  simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,spinCylinderSet,
    isingAssign_read,ENNReal.toReal_ofReal (hp.1 Y σ)]

theorem spinSample_restrict {X Y : Finset (Fin 2 → ℤ)} (h : X ⊆ Y) (σ : Config X 2) :
    measureLaw (spinSample hp Y) X σ = p X σ := by
  rw [(measureLaw_probability _).2.2 X Y h σ,hp.2.2 X Y h σ]
  exact Finset.sum_congr rfl fun _ _ => spinSample_law hp Y _

theorem spinSample_limit : Tendsto (fun Y => measureLaw (spinSample hp Y)) atTop (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro X
  apply tendsto_pi_nhds.mpr
  intro σ
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop X).mono fun _ h => (spinSample_restrict hp h σ).symm)

theorem measureLaw_injective : Function.Injective measureLaw := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  let P (Y : Finset (Fin 2 → ℤ)) := (μ : Measure IsingOmega).map (isingAssign Y)
  have hm : IsProjectiveLimit (α := fun _ : Fin 2 → ℤ => Fin 2) (μ : Measure IsingOmega) P :=
    fun _ => rfl
  apply hm.unique
  intro Y
  apply Measure.ext_of_singleton
  intro σ
  change (ν : Measure IsingOmega).map (isingAssign Y) {σ} =
    (μ : Measure IsingOmega).map (isingAssign Y) {σ}
  rw [Measure.map_apply (isingAssign_continuous _).measurable (measurableSet_singleton _),
    Measure.map_apply (isingAssign_continuous _).measurable (measurableSet_singleton _)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (congrFun (congrFun h Y) σ).symm

include hp in
theorem measureLaw_exists : ∃ μ, measureLaw μ = p := by
  have hc : IsClosed (Set.range measureLaw) := (isCompact_range measureLaw_continuous).isClosed
  exact hc.mem_of_tendsto (spinSample_limit hp) (Eventually.of_forall fun Y => ⟨spinSample hp Y,rfl⟩)

end StationaryStates.Common
