import StationaryStates.Common.OrbitRelative

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem log_continuous_posdef :
    ContinuousOn (fun A : Obs ι => cfc Real.log A) {A : Obs ι | A.PosDef} := by
  letI : CStarAlgebra (Obs ι) := { }
  refine ContinuousOn.cfc_of_mem_nhdsSet (s := {x : ℝ | x ≠ 0}) Real.log ?_
    continuousOn_id (fun A hA => Matrix.PosDef.isHermitian hA)
    (Real.continuousOn_log.mono fun x hx => hx)
  apply isOpen_ne.mem_nhdsSet.mpr
  intro x hx
  obtain ⟨A, hA, ha⟩ := Set.mem_iUnion₂.mp hx
  intro e
  subst x
  exact (spectrum.zero_notMem_iff ℝ).mpr (Matrix.PosDef.isUnit hA) ha

theorem entropyX_tendsto {σ : ℝ → Density ι} (γ : Density ι)
    (hσ : ∀ t : ℝ, 0 ≤ t → (σ t).mat.PosDef) (s : ℝ) (hs : 0 ≤ s)
    (h : ContinuousWithinAt (fun t => (σ t).mat) (Set.Ici 0) s) :
    Tendsto (fun t => entropyX (σ t).mat γ.mat) (𝓝[Set.Ici 0] s)
      (𝓝 (entropyX (σ s).mat γ.mat)) := by
  have ht := (log_continuous_posdef (σ s).mat (hσ s hs)).comp (f := fun t => (σ t).mat) h
    (show Set.MapsTo (fun t => (σ t).mat) (Set.Ici 0) {A : Obs ι | A.PosDef} from hσ)
  exact ht.tendsto.sub_const _

omit [DecidableEq ι] in
theorem realTrace_continuous :
    Continuous (fun A : Obs ι => A.trace.re) := by
  exact Complex.continuous_re.comp ((Matrix.traceLinearMap ι ℂ ℂ).continuous_of_finiteDimensional)

end StationaryStates.Common
