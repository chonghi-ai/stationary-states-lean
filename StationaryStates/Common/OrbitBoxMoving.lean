import StationaryStates.Common.MixingState

/-! A coherent way to test a limit functional on a varying observable.
No convergence in norm of the finite states is required. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]

theorem quasiApprox_seq (A : QuasiLocal d q) :
    ∃ B : ∀ n : ℕ, LocalObs (latticeBox d n) q,
      Tendsto (fun n => quasiInclusion d q n (B n)) atTop (𝓝 A) := by
  let ι := quasiInclusion d q
  have ha : ∀ n : ℕ, ∃ B, dist A (ι n B) <
      Metric.infDist A (Set.range (ι n)) + 1/((n : ℝ)+1) := by
    intro n
    obtain ⟨_,⟨B,rfl⟩,hb⟩ := (Metric.infDist_lt_iff (Set.range_nonempty (ι n))).mp
      (show Metric.infDist A (Set.range (ι n)) < _ + 1/((n : ℝ)+1)
        from lt_add_of_pos_right _ (by positivity))
    exact ⟨B,hb⟩
  choose B hb using ha
  refine ⟨B,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨r,C,hC⟩ := denseBoxes_approx ι (quasiInclusion_dense d q) A (half_pos hε)
  filter_upwards [eventually_ge_atTop r,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with n hr hn
  have hrange : ι r C ∈ Set.range (ι n) :=
    ⟨regionEmbed (latticeBox_mono hr) q C, quasiInclusion_comp hr C⟩
  have hdist := (Metric.infDist_le_dist_of_mem hrange).trans_lt ((dist_comm _ _).trans_lt hC)
  exact (dist_comm _ _).trans_lt ((hb n).trans ((add_lt_add hdist hn).trans_eq (add_halves ε)))

theorem BoxGibbsConvergence.moving {γ : BoxEquilibrium d q} {ω : QuasiLocal d q →L[ℂ] ℂ}
    (h : BoxGibbsConvergence γ ω) {A : QuasiLocal d q}
    {B : ∀ n : ℕ, LocalObs (latticeBox d n) q}
    (hb : Tendsto (fun n => quasiInclusion d q n (B n)) atTop (𝓝 A)) :
    Tendsto (fun n => ((γ n).mat * B n).trace) atTop (𝓝 (ω A)) := by
  let ι := quasiInclusion d q
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨r,C,hC⟩ := denseBoxes_approx ι (quasiInclusion_dense d q) A hδ
  filter_upwards [Metric.tendsto_nhds.mp hb _ hδ, h r C _ hδ] with n hn hc
  obtain ⟨hr,he⟩ := hc
  let D := regionEmbed (latticeBox_mono hr) q C
  have hD : ι n D = ι r C := quasiInclusion_comp hr C
  have h₁ : dist ((γ n).mat * B n).trace ((γ n).mat * D).trace < ε/4+ε/4 := by
    rw [dist_eq_norm, ← Matrix.trace_sub, ← Matrix.mul_sub]
    apply (density_trace_bound _ _).trans_lt
    rw [← quasiInclusion_norm (d := d) (q := q) n, map_sub, ← dist_eq_norm]
    change dist (ι n (B n)) (ι n D) < _
    rw [hD]
    exact (dist_triangle _ A _).trans_lt (add_lt_add hn ((dist_comm _ _).trans_lt hC))
  have h₂ : dist ((γ n).mat * D).trace (ω (ι r C)) < ε/4 := by
    rw [dist_comm,dist_eq_norm]
    exact he
  have h₃ : dist (ω (ι r C)) (ω A) < ε/4 := by
    rw [dist_eq_norm, ← map_sub]
    exact (h.state.apply_le _).trans_lt (by rwa [← dist_eq_norm])
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁
    ((dist_triangle _ _ _).trans_lt (add_lt_add h₂ h₃))).trans_eq (by ring))

end StationaryStates.Common
