import StationaryStates.Common.OrbitCesaro

/-! The averaged functional vanishes on the local generator in the limit,
with the explicit bound 2‖A‖/u at time u. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

theorem quasiCesaro_generator (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q)
    {u : ℝ} (hu : 0 < u) :
    let B := regionToAmbient (quasiInclusion d q) Y A
    quasiCesaro hp hν u (latticeGenerator (quasiInclusion d q) T B) =
      u⁻¹ • (ν (P u B) - ν B) := by
  intro B
  let G := latticeGenerator (quasiInclusion d q) T B
  have h : (∫ t in (0 : ℝ)..u, ν (P t G)) = ν (P u B) - ν (P 0 B) := by
    have hd := (hp.2.2.2.2.2.2.2.1 Y A).2.2
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.le
      ((quasiFlow_test_uniform hp ν B).continuousOn.mono Set.Icc_subset_Ici_self)
      ?_ (quasiOrbit_integrable hp ν G hu.le)
    intro t ht
    have he := orbit_semigroup_deriv P hp.2.2.2.1 B G hd t ht.1.le
    exact (ν.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (he.mono Set.Ioi_subset_Ici_self)
  rw [hp.2.2.1,ContinuousLinearMap.id_apply] at h
  rw [quasiCesaro_apply hp hν _ hu,h]

theorem quasiCesaro_generator_bound (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q)
    {u : ℝ} (hu : 0 < u) :
    ‖quasiCesaro hp hν u (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) Y A))‖ ≤ u⁻¹ * (2 * ‖A‖) := by
  rw [quasiCesaro_generator hp hν Y A hu,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hu.le)
  rw [two_mul,← regionToAmbient_norm (quasiInclusion d q) quasiInclusion_norm (NeZero.pos q) Y A]
  exact (norm_sub_le _ _).trans (add_le_add ((hν.evolve hp hu.le).apply_le _) (hν.apply_le _))

theorem quasiCesaro_generator_tendsto (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    Tendsto (fun u => quasiCesaro hp hν u (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) Y A))) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (2 * ‖A‖)
  rw [zero_mul] at h
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hu => quasiCesaro_generator_bound hp hν Y A hu) h)

end StationaryStates.Common
