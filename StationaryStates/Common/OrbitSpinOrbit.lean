import StationaryStates.Common.OrbitSpinRestriction

/-! Weak convergence and clustering of spin laws can be checked in
all cylinder coordinates. This applies to the actual evolved measures. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

variable {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2} {T : FiniteSystem 2 2}
    (hp : QuasiDynamics T P) (μ : TISpinMeasure)

theorem measureLaw_tendsto_iff {ι : Type} {l : Filter ι} {f : ι → SpinMeasure} {ν : SpinMeasure} :
    Tendsto f l (𝓝 ν) ↔ Tendsto (measureLaw ∘ f) l (𝓝 (measureLaw ν)) :=
  measureLaw_inducing.tendsto_nhds_iff

theorem measureLaw_cluster_iff {ι : Type} {l : Filter ι} {f : ι → SpinMeasure} {ν : SpinMeasure} :
    MapClusterPt ν l f ↔ MapClusterPt (measureLaw ν) l (measureLaw ∘ f) :=
  measureLaw_inducing.mapClusterPt_iff.symm

theorem spinMeasureOrbit_cluster_iff (ν : SpinMeasure) :
    MapClusterPt ν atTop (spinMeasureOrbit hp μ) ↔
      MapClusterPt (measureLaw ν) atTop (spinLaw P (tiSpinHomeomorph μ)) := by
  rw [measureLaw_cluster_iff]
  apply EventuallyEq.mapClusterPt_iff
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact spinMeasureOrbit_law hp μ ht

theorem spinMeasureOrbit_nonconvergent {ν ω : SpinMeasure} (hne : ν ≠ ω)
    (hν : MapClusterPt ν atTop (spinMeasureOrbit hp μ))
    (hω : MapClusterPt ω atTop (spinMeasureOrbit hp μ)) :
    ¬ ∃ ξ, Tendsto (spinMeasureOrbit hp μ) atTop (𝓝 ξ) := by
  rintro ⟨ξ,hξ⟩
  have ht := measureLaw_tendsto_iff.mp hξ
  exact hne (measureLaw_injective
    ((cylinder_cluster_unique (measureLaw_cluster_iff.mp hν) ht).trans
      (cylinder_cluster_unique (measureLaw_cluster_iff.mp hω) ht).symm))

theorem spinMeasureOrbit_integrals {t : ℝ} (ht : 0 ≤ t)
    {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    (∫ η, isingSymbol A η ∂(spinMeasureOrbit hp μ t : Measure IsingOmega)) =
      ∫ η, isingSymbol (P t A) η ∂(μ.val : Measure IsingOmega) :=
  (spinMeasureOrbit_integral hp μ ht hA).symm

theorem spinMeasureOrbit_event {t : ℝ} (ht : 0 ≤ t) (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    (spinMeasureOrbit hp μ t : Measure IsingOmega).real (spinCylinderSet Y σ) =
      (spinIntegral μ.val (P t (regionToAmbient (quasiInclusion 2 2) Y (Matrix.single σ σ 1)))).re := by
  change measureLaw (spinMeasureOrbit hp μ t) Y σ = _
  rw [spinMeasureOrbit_law hp μ ht,spinLaw,classicalLift_spinIntegral]
  rfl

end StationaryStates.Common
