import StationaryStates.Common.OrbitBallEntropy

/-! On growing balls the mixing weight, the predual residual and the
absolute entropy production all tend to zero. -/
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


theorem volumeMixWeight_ball (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ℤ) :
    Tendsto (fun n => volumeMixWeight (latticeBall n x).card) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (latticeBall n x).card) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
    intro n
    rw [card_latticeBall]
    exact (show n ≤ 2*n+1 by omega).trans
      ((pow_one (2*n+1)).symm.le.trans (pow_le_pow_right₀ (by omega) hd))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp ht))

theorem profile_volume_decay (d : ℕ) (x : Fin d → ℤ) (C c J : ℝ) (hc : 0 < c) :
    Tendsto (fun n => decayProfile d C c n * (J * (latticeBall n x).card)) atTop (𝓝 0) := by
  apply (stepCount_exponential d d C c (2*J) hc).congr'
  filter_upwards with n
  rw [card_latticeBall]
  ring

include hβ hq hR hr htr hf hF hstat

theorem ballEntropy_decay (x : Fin d → ℤ) :
    (∀ᶠ n : ℕ in atTop, (regularizedRestriction β Φ hΦ hν (latticeBall n x)).mat.PosDef) ∧
    Tendsto (fun n => matrixTraceNorm (boxPreGen β κ (boxHamiltonian (latticeBall n x) q Φ)
      (boxHamiltonian_hermitian (latticeBall n x) q Φ hΦ)
      (outerSpin F (ball_center x n)) (hν.density (latticeBall n x)).mat)) atTop (𝓝 0) ∧
    Tendsto (ballEntropy β κ Φ hΦ F hν x) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,h⟩ := ballEntropy_bounds β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF hν hstat x
  refine ⟨(eventually_ge_atTop 1).mono fun n hn => (h n hn).1,?_,?_⟩
  · exact squeeze_zero' (Eventually.of_forall fun _ => matrixTraceNorm_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn => (h n hn).2.1) (polynomial_tail_zero d C c hC hc)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (profile_volume_decay d x C c (1 + gibbsVolumeRate q β (originInteractionNorm Φ)) hc)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact (h n hn).2.2

end StationaryStates.Common
