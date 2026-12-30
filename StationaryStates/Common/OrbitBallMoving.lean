import StationaryStates.Common.OrbitBallFilters

/-! Approximate an arbitrary quasi-local observable along balls at a given site.
The regularized restrictions converge even on varying norm-convergent inputs. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)
    (hstat : QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν)
    {x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} (hx : x ∈ D)


theorem quasiApprox_ball (x : Fin d → ℤ) (A : QuasiLocal d q) :
    ∃ B : ∀ n : ℕ, LocalObs (latticeBall n x) q,
      Tendsto (fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x) (B n))
        atTop (𝓝 A) := by
  let ι := fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x)
  have ha : ∀ n : ℕ, ∃ B, dist A (ι n B) <
      Metric.infDist A (Set.range (ι n)) + 1/((n : ℝ)+1) := by
    intro n
    obtain ⟨_,⟨B,rfl⟩,hb⟩ := (Metric.infDist_lt_iff (Set.range_nonempty (ι n))).mp
      (show Metric.infDist A (Set.range (ι n)) < _ + 1/((n : ℝ)+1)
        from lt_add_of_pos_right _ (by positivity))
    exact ⟨B,hb⟩
  choose B hb using ha
  refine ⟨B,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨r,C,hC⟩ := denseBoxes_approx (quasiInclusion d q) (quasiInclusion_dense d q)
    A (half_pos hε)
  filter_upwards [stepCount_ball_cover x (latticeBox d r),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))] with n hr hn
  have hrange : quasiInclusion d q r C ∈ Set.range (ι n) :=
    ⟨regionEmbed hr q C, (regionToAmbient_comp (quasiInclusion d q) quasiInclusion_comp hr C).trans
      (regionToAmbient_box _ quasiInclusion_comp r C)⟩
  have hdist := (Metric.infDist_le_dist_of_mem hrange).trans_lt ((dist_comm _ _).trans_lt hC)
  exact (dist_comm _ _).trans_lt ((hb n).trans ((add_lt_add hdist hn).trans_eq (add_halves ε)))

theorem quasiApprox_ball_norm {C : QuasiLocal d q} {B : ∀ n, LocalObs (latticeBall n x) q}
    (hB : Tendsto (fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x) (B n))
      atTop (𝓝 C)) : Tendsto (fun n => ‖B n‖) atTop (𝓝 ‖C‖) := by
  simpa only [regionToAmbient_norm _ quasiInclusion_norm (NeZero.pos q)] using hB.norm

include hd in
theorem regularizedRestriction_moving {C : QuasiLocal d q}
    {B : ∀ n, LocalObs (latticeBall n x) q}
    (hB : Tendsto (fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x) (B n))
      atTop (𝓝 C)) :
    Tendsto (fun n => ((regularizedRestriction β Φ hΦ hν (latticeBall n x)).mat * B n).trace)
      atTop (𝓝 (ν C)) := by
  have hl : Tendsto (fun n =>
      ((regularizedRestriction β Φ hΦ hν (latticeBall n x)).mat * B n).trace -
        ν (regionToAmbient (quasiInclusion d q) (latticeBall n x) (B n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hw := ((volumeMixWeight_ball d hd x).const_mul 2).mul (quasiApprox_ball_norm hB)
    rw [mul_zero, zero_mul] at hw
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
    filter_upwards with n
    rw [← hν.density_pair]
    exact volumeMix_diff (hν.density _) _ _ _
  simpa only [Function.comp_def,sub_add_cancel, zero_add] using
    hl.add ((ν.continuous.tendsto C).comp hB)

end StationaryStates.Common
