import StationaryStates.Common.ClassicalShift

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}
    {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}

def cylinderRead (ξ : WeakDual ℂ (QuasiLocal 2 2)) : DlrLaw :=
  fun Y σ => (ξ (regionToAmbient (quasiInclusion 2 2) Y (Matrix.single σ σ 1))).re

theorem cylinderRead_continuous : Continuous cylinderRead := by
  refine continuous_pi fun Y => continuous_pi fun σ => ?_
  exact Complex.continuous_re.comp (quasiWeak_eval _)

theorem cylinderRead_state (hν : QuasiState ν) :
    cylinderRead (StrongDual.toWeakDual ν) = dlrLawOf hν := by
  funext Y σ
  change (ν (regionToAmbient (quasiInclusion 2 2) Y (Matrix.single σ σ 1))).re = _
  rw [← hν.density_pair,Matrix.trace_mul_single]
  simp only [MulOpposite.op_one,one_smul,dlrLawOf]

theorem cylinder_cluster_unique {f : ℝ → DlrLaw} {p q : DlrLaw}
    (h : MapClusterPt p atTop f) (hl : Tendsto f atTop (𝓝 q)) : p = q := by
  haveI : (𝓝 p ⊓ map f atTop).NeBot := h
  exact tendsto_nhds_unique (f:=id) (l:=𝓝 p ⊓ map f atTop)
    (tendsto_id.mono_left inf_le_left) (tendsto_id.mono_left (inf_le_right.trans hl))

theorem phase_nonconvergence {p q : DlrLaw} (hpq : p ≠ q)
    (hp : MapClusterPt p atTop (cylinderRead ∘ quasiWeakOrbit P ν))
    (hq : MapClusterPt q atTop (cylinderRead ∘ quasiWeakOrbit P ν)) :
    ¬ ∃ ξ, Tendsto (quasiWeakOrbit P ν) atTop (𝓝 ξ) := by
  rintro ⟨ξ,hξ⟩
  have ht := cylinderRead_continuous.continuousAt.tendsto.comp hξ
  exact hpq ((cylinder_cluster_unique hp ht).trans (cylinder_cluster_unique hq ht).symm)

end StationaryStates.Common
