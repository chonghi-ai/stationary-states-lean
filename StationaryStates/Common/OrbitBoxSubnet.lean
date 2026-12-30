import StationaryStates.Common.OrbitDualExtension
import StationaryStates.Common.OrbitBoxMoving

/-! A subnet of increasing boxes, with convergence on norm-convergent
observable sequences. This also includes the full-convergence case. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d q : ℕ} [NeZero q] {γ : BoxEquilibrium d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ} {F : Filter ℕ}

def BoxLimitAlong (γ : BoxEquilibrium d q) (F : Filter ℕ)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ∀ (A : QuasiLocal d q) (B : ∀ n, LocalObs (latticeBox d n) q),
    Tendsto (fun n => quasiInclusion d q n (B n)) atTop (𝓝 A) →
    Tendsto (fun n => ((γ n).mat * B n).trace) F (𝓝 (ω A))

theorem BoxGibbsConvergence.along (h : BoxGibbsConvergence γ ω) :
    BoxLimitAlong γ atTop ω := fun _ _ hb => h.moving hb

theorem boxLimitAlong_ultrafilter (γ : BoxEquilibrium d q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) : ∃ ω, BoxLimitAlong γ U ω := by
  obtain ⟨ν,ω,hν,hω⟩ := density_weak_limit γ U
  refine ⟨ω, fun A B hb => ?_⟩
  have h : Tendsto (fun n => ν n A) (U : Filter ℕ) (𝓝 (ω A)) :=
    (quasiWeak_eval A).continuousAt.tendsto.comp hω
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε),
    Metric.tendsto_nhds.mp (hb.mono_left hU) _ (half_pos hε)] with n hn hb'
  rw [← (hν n).2]
  refine (dist_triangle _ (ν n A) _).trans_lt ((add_lt_add ?_ hn).trans_eq (add_halves ε))
  rw [dist_eq_norm, ← map_sub]
  apply (ContinuousLinearMap.le_of_opNorm_le _ (hν n).1 _).trans_lt
  rwa [one_mul, ← dist_eq_norm]

theorem boxLimitAlong_exists (γ : BoxEquilibrium d q) :
    ∃ (F : Filter ℕ) (ω : QuasiLocal d q →L[ℂ] ℂ),
      F.NeBot ∧ F ≤ atTop ∧ BoxLimitAlong γ F ω := by
  obtain ⟨ω,hω⟩ := boxLimitAlong_ultrafilter γ (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  exact ⟨_,ω,inferInstance,Ultrafilter.of_le _,hω⟩

theorem BoxLimitAlong.state [F.NeBot] (h : BoxLimitAlong γ F ω) : QuasiState ω := by
  constructor
  · have ht := h 1 (fun _ => 1) (by simpa only [map_one] using
      (tendsto_const_nhds (x := (1 : QuasiLocal d q)) (f := (atTop : Filter ℕ))))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => by dsimp only; rw [Matrix.mul_one,(γ n).normalized]))
  · intro A
    obtain ⟨B,hB⟩ := quasiApprox_seq A
    have ht := h (star A * A) (fun n => star (B n) * B n)
      (by simpa only [map_mul,map_star] using hB.star.mul hB)
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n =>
      posSemidef_trace_product (γ n).positive (Matrix.posSemidef_conjTranspose_mul_self _)

end StationaryStates.Common
