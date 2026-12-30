import StationaryStates.Common.ClassicalLift

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}
    {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}

theorem classicalLift_continuous (A : QuasiLocal 2 2) :
    Continuous (fun m => classicalLift m A) := by
  rw [continuous_iff_continuousAt]
  intro m
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,hB,he⟩ := Metric.mem_closure_iff.mp (quasiInclusion_dense 2 2 A) (ε/3) (by positivity)
  have hl : Continuous (fun p => classicalLift p B) := by
    obtain ⟨n,C,rfl⟩ := Set.mem_iUnion.mp hB
    rw [← regionToAmbient_box _ quasiInclusion_comp n C]
    exact classicalLift_continuous_local _ C
  have hle (p : TIClassical) : dist (classicalLift p A) (classicalLift p B) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at he
    exact ((classicalLift_state p).apply_le _).trans_lt he
  filter_upwards [Metric.tendsto_nhds.mp (hl.tendsto m) (ε/3) (by positivity)] with p hp
  refine lt_of_le_of_lt (dist_triangle _ (classicalLift p B) _) ?_
  have ht := dist_triangle (classicalLift p B) (classicalLift m B) (classicalLift m A)
  rw [dist_comm (classicalLift m B)] at ht
  linarith [hle m,hle p]

def spinLaw (P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2) (m : TIClassical) : ℝ → DlrLaw :=
  cylinderRead ∘ quasiWeakOrbit P (classicalLift m)

theorem spinLaw_continuous (t : ℝ) :
    Continuous (fun m => spinLaw P m t) := by
  refine continuous_pi fun Y => continuous_pi fun σ => ?_
  exact Complex.continuous_re.comp (classicalLift_continuous
    (P t (regionToAmbient (quasiInclusion 2 2) Y (Matrix.single σ σ 1))))

end StationaryStates.Common
