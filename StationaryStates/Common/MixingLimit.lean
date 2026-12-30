import StationaryStates.Common.MixingState

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {γ : BoxEquilibrium d q} {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

def QuasiConverges (W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ∀ B : QuasiLocal d q, Tendsto (fun t : ℝ => W t B) atTop (𝓝 (ω B • 1))

theorem MixingApproximation.converges (ha : MixingApproximation W γ)
    (hp : QuasiDynamics T W) :
    ∃ ω, QuasiState ω ∧ QuasiConverges W ω ∧ BoxGibbsConvergence γ ω := by
  obtain ⟨u,hu,h1⟩ := quasi_unit_functional d q
  obtain ⟨ω,hω⟩ := quasiCluster_exists hp u
  have hb := hω.mixing_gibbs hu h1 ha
  have hst := hb.state
  refine ⟨ω,hst,?_,hb⟩
  let L := ω.smulRight (1 : QuasiLocal d q)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one (fun A => ?_)
    rw [one_mul,ContinuousLinearMap.smulRight_apply,norm_smul,quasi_unit_norm,mul_one]
    exact hst.apply_le A
  intro B
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨r,A,hA⟩ := denseBoxes_approx (quasiInclusion d q) (quasiInclusion_dense d q) B hδ
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp (hω.mixing_local hu h1 ha r A) _ hδ] with t ht hn
  apply (boxContract_pair (W t) L (hp.2.2.2.2.2.1 t ht).2.2 hL B ((quasiInclusion d q) r A)).trans_lt
  change dist _ _ + dist _ (ω ((quasiInclusion d q) r A) • (1 : QuasiLocal d q)) + _ < ε
  linarith only [hA,hn]

theorem QuasiConverges.invariant (h : QuasiConverges W ω) (hp : QuasiDynamics T W)
    (s : ℝ) (hs : 0 ≤ s) (B : QuasiLocal d q) : ω (W s B) = ω B := by
  have ht : Tendsto (fun t : ℝ => t+s) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have he : ω (W s B) • (1 : QuasiLocal d q) = ω B • 1 := by
    refine tendsto_nhds_unique (h (W s B)) (((h B).comp ht).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h₀
    simp only [Function.comp_apply,hp.2.2.2.1 t s h₀ hs,ContinuousLinearMap.comp_apply]
  have h0 := congrArg norm (sub_eq_zero.mpr he)
  rwa [←sub_smul,norm_smul,quasi_unit_norm,mul_one,norm_zero,norm_eq_zero,sub_eq_zero] at h0

theorem QuasiConverges.eval (h : QuasiConverges W ω) (hν : ν 1 = 1)
    (B : QuasiLocal d q) : Tendsto (fun t => ν (W t B)) atTop (𝓝 (ω B)) := by
  have ht := (ν.continuous.tendsto _).comp (h B)
  rwa [map_smul,hν,smul_eq_mul,mul_one] at ht

theorem QuasiConverges.unique (h : QuasiConverges W ω) (hν : ν 1 = 1)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ B, ν (W t B) = ν B) : ν = ω := by
  ext B
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hinv t ht B).symm)) (h.eval hν B)

end StationaryStates.Common
