import StationaryStates.Common.OrbitWeak

/-! Weak-star compactness for trajectories, the single-limit-point
criterion, and recurrence of a periodic initial state. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} [NeZero q]
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}
variable {T : FiniteSystem d q} (hP : QuasiDynamics T P)
include hP

theorem quasiWeakOrbit_bounded (ν : QuasiLocal d q →L[ℂ] ℂ) :
    ∀ᶠ t in atTop, quasiWeakOrbit P ν t ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (QuasiLocal d q)) ‖ν‖ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact (ν.opNorm_comp_le (P t)).trans ((mul_le_mul_of_nonneg_left
    (hP.2.2.2.2.2.1 t ht).2.2 (norm_nonneg ν)).trans_eq (mul_one _))

theorem quasiCluster_exists (ν : QuasiLocal d q →L[ℂ] ℂ) : ∃ ω, QuasiCluster P ν ω := by
  obtain ⟨ξ,_,hξ⟩ := (WeakDual.isCompact_closedBall ℂ
    (0 : StrongDual ℂ (QuasiLocal d q)) ‖ν‖).exists_mapClusterPt_of_frequently
      (quasiWeakOrbit_bounded hP ν).frequently
  exact ⟨WeakDual.toStrongDual ξ,hξ⟩

theorem quasiWeakOrbit_limit (h : ∀ ρ, QuasiCluster P ν ρ → ρ = ω) :
    Tendsto (quasiWeakOrbit P ν) atTop (𝓝 (StrongDual.toWeakDual ω)) := by
  refine (WeakDual.isCompact_closedBall ℂ
    (0 : StrongDual ℂ (QuasiLocal d q)) ‖ν‖).tendsto_nhds_of_unique_mapClusterPt
      (quasiWeakOrbit_bounded hP ν) ?_
  intro ξ _ hξ
  exact congrArg StrongDual.toWeakDual (h (WeakDual.toStrongDual ξ) hξ)

theorem quasiCluster_periodic {s : ℝ} (hs : 0 < s) (hν : ∀ B, ν (P s B) = ν B) :
    QuasiCluster P ν ν := by
  have htop : Tendsto (fun n : ℕ => s*n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hs).mpr tendsto_natCast_atTop_atTop
  have h : ∀ n : ℕ, ν.comp (P (s*n)) = ν := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, mul_zero, hP.2.2.1]
      rfl
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm, hP.2.2.2.1 s _ hs.le (by positivity)]
      ext B
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hν]
      exact DFunLike.congr_fun ih B
  apply MapClusterPt.of_comp htop
  apply Tendsto.mapClusterPt
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    congrArg StrongDual.toWeakDual (h n).symm)

end StationaryStates.Common
