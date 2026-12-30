import StationaryStates.Common.KsForward

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable (β κ J : ℝ) (hκ : 0 < κ) {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) (μ : TISpinMeasure)

theorem ksOrbit_eval (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ksAverage (spinMeasureOrbit hp μ t) Y f =
      spinIntegral μ.val (P t (isingCylinder Y f)) := by
  rw [spinMeasureOrbit_integral hp μ ht (isingCylinder_mem Y f)]
  simp only [ksAverage,isingSymbol_apply,isingEval_cylinder]

theorem ksOrbit_rhs (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ksRhs J (isingRate β κ) Y f (spinMeasureOrbit hp μ t) =
      spinIntegral μ.val (P t (latticeGenerator (quasiInclusion 2 2) (isingSystem β κ J hκ)
        (isingCylinder Y f))) := by
  rw [isingGenerator_sum,map_sum,map_sum,ksRhs]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [spinMeasureOrbit_integral hp μ ht
    (isingSite_preserves β κ J hκ x (isingCylinder_mem Y f))]
  simp only [ksAverage,ksUpdate_eval,isingSymbol_apply,
    isingSite_eval β κ J hκ x _ (isingCylinder_mem Y f),isingEval_cylinder]

theorem ksOrbit_forward :
    KsForward J (isingRate β κ) μ.val (spinMeasureOrbit hp μ) := by
  refine ⟨spinMeasureOrbit_zero hp μ,fun Y f => ?_⟩
  have ho {u : ℝ} (hu : 0 ≤ u) := ksOrbit_eval β κ J hκ hp μ Y f hu
  have hc := hp.2.2.2.2.1 (isingCylinder Y f)
  refine ⟨((spinIntegral μ.val).continuous.comp_continuousOn hc).congr
    (fun _ hu => ho hu),fun t ht => ?_⟩
  rw [ksOrbit_rhs β κ J hκ hp μ Y f ht]
  have hd := orbit_semigroup_deriv P hp.2.2.2.1 (isingCylinder Y f)
    (latticeGenerator (quasiInclusion 2 2) (isingSystem β κ J hκ) (isingCylinder Y f))
    (hp.2.2.2.2.2.2.2.1 Y (Matrix.diagonal f)).2.2 t ht
  exact (((spinIntegral μ.val).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd).congr
    (fun _ hu => ho (ht.trans hu)) (ho ht)

end StationaryStates.Common
