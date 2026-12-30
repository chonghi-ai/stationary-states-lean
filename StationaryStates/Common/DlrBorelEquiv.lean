import StationaryStates.Common.DlrSpecification

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {X Y W Z : Finset (Fin 2 → ℤ)} {β J : ℝ} {μ : SpinMeasure}

theorem dlrJoint_total (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    dlrJoint μ X σ Set.univ = measureLaw μ Y σ := by
  rw [dlrJoint,Set.preimage_univ,Set.univ_inter,measureLaw]

theorem IsingDLR.toBorel (hp : IsingDLR β J (measureLaw μ)) : BorelGibbs β J μ := by
  intro X Y h a b E he
  let F := fun s => dlrJoin h.subset s b
  let q := fun s => dlrJoint μ X (F s) E
  have hb : dlrJoint μ X b E = ∑ s, q s := (dlrJoint_sum μ h.subset b he).symm
  have hz := (dlrZ_pos β J h.subset b).ne'
  rw [div_mul_eq_mul_div,eq_div_iff hz,hb,dlrZ,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hs := dlrJoin_off h.subset a c b
  rw [dlrJoint_borel hp h hs he,dlrWeight_change β J (F a) (F c)]
  dsimp only [q,F]
  ring

theorem BorelGibbs.toIsing (hp : BorelGibbs β J μ) : IsingDLR β J (measureLaw μ) := by
  intro X Y h σ τ hs
  have eqb : restrictCfg (show Y \ X ⊆ Y from Finset.sdiff_subset) σ =
      restrictCfg (show Y \ X ⊆ Y from Finset.sdiff_subset) τ := by
    funext i
    exact hs _ (Finset.mem_sdiff.mp i.property).2
  have hh (ρ : Config Y 2) := hp X Y h (restrictCfg h.subset ρ)
    (restrictCfg Finset.sdiff_subset ρ) Set.univ MeasurableSet.univ
  simp only [dlrJoin_eq,dlrJoint_total] at hh
  rw [hh σ,hh τ,eqb,dlrWeight_change β J σ τ]
  ring

theorem dlrBorel_iff (β J : ℝ) (μ : SpinMeasure) :
    IsingDLR β J (measureLaw μ) ↔ BorelGibbs β J μ :=
  ⟨IsingDLR.toBorel,BorelGibbs.toIsing⟩

/-- Aizenman's convex decomposition with actual probability measures. -/
def BorelPhaseInput (β J : ℝ) (p q : SpinMeasure) : Prop :=
  BorelGibbs β J p ∧ BorelGibbs β J q ∧
  ∀ ν : SpinMeasure, BorelGibbs β J ν → ∃ a ∈ Set.Icc (0:ℝ) 1,
    ∀ E : Set IsingOmega, MeasurableSet E → (ν : Measure IsingOmega).real E =
      a * (p : Measure IsingOmega).real E + (1-a) * (q : Measure IsingOmega).real E

theorem borelPhase_transfer {p q : SpinMeasure} (hp : BorelPhaseInput β J p q) :
    AizenmanHiguchi β J (measureLaw p) (measureLaw q) := by
  refine ⟨measureLaw_probability p,measureLaw_probability q,hp.1.toIsing,
    hp.2.1.toIsing,fun l hl hd => ?_⟩
  obtain ⟨ν,rfl⟩ := measureLaw_exists hl
  obtain ⟨a,ha,hg⟩ := hp.2.2 ν hd.toBorel
  refine ⟨a,ha,?_⟩
  funext Z s
  exact hg _ (spinCylinder_measurable Z s)

end StationaryStates.Common
