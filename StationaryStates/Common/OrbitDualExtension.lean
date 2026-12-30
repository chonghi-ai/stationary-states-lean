import StationaryStates.Common.KmsGaussian

/-! Extend each finite density functional, preserving its norm, then use
weak-star compactness along any ultrafilter. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]

theorem density_extend_box {n : ℕ} (ρ : Density (Config (latticeBox d n) q)) :
    ∃ ν : QuasiLocal d q →L[ℂ] ℂ, ‖ν‖ ≤ 1 ∧
      ∀ A, ν (quasiInclusion d q n A) = (ρ.mat * A).trace := by
  let f : LocalObs (latticeBox d n) q →ₗ[ℂ] ℂ :=
    { toFun := fun A => (ρ.mat * A).trace
      map_add' := by intro A B; rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro z A; rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  let I : LocalObs (latticeBox d n) q →ₗᵢ[ℂ] QuasiLocal d q :=
    { toLinearMap := (quasiInclusion d q n).toAlgHom.toLinearMap
      norm_map' := quasiInclusion_norm n }
  let g := f.comp I.equivRange.symm.toLinearEquiv.toLinearMap
  have h : ∀ A, ‖g A‖ ≤ 1 * ‖A‖ := by
    intro A
    exact (density_trace_bound ρ (I.equivRange.symm A)).trans_eq
      ((I.equivRange.symm.norm_map A).trans (one_mul _).symm)
  obtain ⟨ν,hν,hb⟩ := exists_extension_norm_eq I.range (g.mkContinuous 1 h)
  refine ⟨ν,hb.le.trans ((g.mkContinuous 1 h).opNorm_le_bound zero_le_one h),fun A => ?_⟩
  exact (hν (I.equivRange A)).trans (congrArg f (I.equivRange.symm_apply_apply A))

theorem density_weak_limit (γ : BoxEquilibrium d q) (U : Ultrafilter ℕ) :
    ∃ (ν : ℕ → QuasiLocal d q →L[ℂ] ℂ) (ω : QuasiLocal d q →L[ℂ] ℂ),
      (∀ n, ‖ν n‖ ≤ 1 ∧ ∀ A, ν n (quasiInclusion d q n A) = ((γ n).mat * A).trace) ∧
      Tendsto (fun n => StrongDual.toWeakDual (ν n)) (U : Filter ℕ)
        (𝓝 (StrongDual.toWeakDual ω)) := by
  choose ν hν using fun n => density_extend_box (γ n)
  let f := fun n => StrongDual.toWeakDual (ν n)
  have hc := WeakDual.isCompact_closedBall ℂ (0 : StrongDual ℂ (QuasiLocal d q)) 1
  have hm : ∀ᶠ n in (U : Filter ℕ),
      f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (QuasiLocal d q)) 1 := by
    filter_upwards with n
    rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
    exact (hν n).1
  obtain ⟨ξ,_,hξ⟩ := hc.ultrafilter_le_nhds' (U.map f) hm
  exact ⟨ν,WeakDual.toStrongDual ξ,hν,hξ⟩

end StationaryStates.Common
