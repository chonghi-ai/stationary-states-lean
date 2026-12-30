import StationaryStates.Common.KsUnique
import StationaryStates.Common.KsOrbit

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

def ksClassicalPairs (J : ℝ) (r : ℝ → ℝ) (p q : SpinMeasure) : Set TISpinMeasure :=
  {μ | ∃ v : ℝ → SpinMeasure, KsForward J r μ.val v ∧
    MapClusterPt p atTop v ∧ MapClusterPt q atTop v}

/-- A fixed rate, one classical solution per initial law in a dense set.
    Neither the quantum orbit nor uniqueness of any dynamics is an input. -/
def KSClassicalInput (β J threshold : ℝ) (r : ℝ → ℝ) (p q : SpinMeasure) : Prop :=
  threshold < β*J → IsingRateConditions β J r →
    p ≠ q ∧ IsingDLR β J (measureLaw p) ∧ IsingDLR β J (measureLaw q) ∧
    Dense (ksClassicalPairs J r p q)

variable (β κ J : ℝ) (hκ : 0 < κ) {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) (μ : TISpinMeasure)

theorem ksOrbit_eq {v : ℝ → SpinMeasure} (hv : KsForward J (isingRate β κ) μ.val v)
    {t : ℝ} (ht : 0 ≤ t) : v t = spinMeasureOrbit hp μ t :=
  ksForward_unique hv (ksOrbit_forward β κ J hκ hp μ) ht

include hp in
theorem ksOrbit_cluster {v : ℝ → SpinMeasure} (hv : KsForward J (isingRate β κ) μ.val v)
    (p : SpinMeasure) :
    MapClusterPt p atTop v ↔ MapClusterPt (measureLaw p) atTop (spinLaw P (tiSpinHomeomorph μ)) := by
  have he : v =ᶠ[atTop] spinMeasureOrbit hp μ := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ksOrbit_eq β κ J hκ hp μ hv ht
  exact he.mapClusterPt_iff.trans (spinMeasureOrbit_cluster_iff hp μ p)

include hp in
theorem ksDenseTransfer {p q : SpinMeasure}
    (hd : Dense (ksClassicalPairs J (isingRate β κ) p q)) :
    Dense (spinTwoPhases P (measureLaw p) (measureLaw q)) := by
  refine (tiSpinHomeomorph.surjective.denseRange.dense_image tiSpinHomeomorph.continuous hd).mono ?_
  rintro _ ⟨ν,⟨v,hv,hp₁,hq₁⟩,rfl⟩
  exact ⟨(ksOrbit_cluster β κ J hκ hp ν hv p).mp hp₁,
    (ksOrbit_cluster β κ J hκ hp ν hv q).mp hq₁⟩

end StationaryStates.Common
