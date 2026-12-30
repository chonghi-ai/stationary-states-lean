import StationaryStates.Common.IsingCollar

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator
variable {X Y W Z : Finset (Fin 2 → ℤ)} {β J : ℝ} {μ : SpinMeasure}

def NearestGibbs (β J : ℝ) (μ : SpinMeasure) : Prop :=
  ∀ X Y (h : IsingCover X Y) (a : Config X 2) (b : Config (Y \ X) 2)
    (E : Set IsingOmega), MeasurableSet E →
    dlrJoint μ X (dlrJoin h.1 a b) E =
      dlrWeight β J (dlrJoin h.1 a b) / dlrZ β J h.1 b * dlrJoint μ X b E

theorem IsingDLR.toNearest (hp : IsingDLR β J (measureLaw μ)) : NearestGibbs β J μ := by
  intro X Y h a b E he
  let F := fun s => dlrJoin h.1 s b
  let q := fun s => dlrJoint μ X (F s) E
  have hb : dlrJoint μ X b E = ∑ s, q s := (dlrJoint_sum μ h.1 b he).symm
  have hz := (dlrZ_pos β J h.1 b).ne'
  rw [div_mul_eq_mul_div,eq_div_iff hz,hb,dlrZ,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hs := dlrJoin_off h.1 a c b
  rw [dlrJoint_nearest hp h hs he,dlrWeight_change β J (F a) (F c)]
  dsimp only [q,F]
  ring

theorem nearestGibbs_iff (β J : ℝ) (μ : SpinMeasure) :
    NearestGibbs β J μ ↔ BorelGibbs β J μ :=
  ⟨fun h X Y g => h X Y g.ising,fun h => h.toIsing.toNearest⟩

/-- One coefficient for a law, shared by all Borel tests. -/
def NearestPhaseInput (β J : ℝ) (p q : SpinMeasure) : Prop :=
  NearestGibbs β J p ∧ NearestGibbs β J q ∧
  ∀ ν : SpinMeasure, NearestGibbs β J ν → ∃ a ∈ Set.Icc (0:ℝ) 1,
    ∀ E : Set IsingOmega, MeasurableSet E → (ν : Measure IsingOmega).real E =
      a * (p : Measure IsingOmega).real E + (1-a) * (q : Measure IsingOmega).real E

theorem nearestPhase_iff (β J : ℝ) (p q : SpinMeasure) :
    NearestPhaseInput β J p q ↔ BorelPhaseInput β J p q := by
  unfold NearestPhaseInput BorelPhaseInput
  simp only [nearestGibbs_iff]

theorem ksNearest_iff (β J threshold : ℝ) (r : ℝ → ℝ) (p q : SpinMeasure) :
    KSBorelInput β J threshold r p q ↔
      (threshold < β*J → IsingRateConditions β J r →
        p ≠ q ∧ NearestGibbs β J p ∧ NearestGibbs β J q ∧ Dense (ksClassicalPairs J r p q)) := by
  unfold KSBorelInput
  simp only [nearestGibbs_iff]

end StationaryStates.Common
