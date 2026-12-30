import StationaryStates.Common.UcpExponential

/-! A product rule for strongly continuous, uniformly bounded operator paths.
No norm-continuity or operator-valued derivative is assumed for the path. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

variable {E : Type} [CStarAlgebra E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] (Q : ℝ → E →L[ℂ] F)
    {C : ℝ} (hB : ∀ t : ℝ, 0 ≤ t → ‖Q t‖ ≤ C)
    (hC : ∀ x : E, ContinuousOn (fun t => Q t x) (Set.Ici 0))

include hB hC

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem orbit_apply_tendsto {u : ℝ} (hu : 0 ≤ u) {l : Filter ℝ} (hl : l ≤ 𝓝[Set.Ici 0] u)
    {x : ℝ → E} {y : E} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun v => Q v (x v)) l (𝓝 (Q u y)) := by
  have h0 : Tendsto (fun v => C * dist (x v) y) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul C
  refine ((hC y u hu).tendsto.mono_left hl).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [Eventually.filter_mono hl self_mem_nhdsWithin] with v hv
  rw [dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (Q v).le_of_opNorm_le (hB v hv) _

theorem orbit_apply_derivative {u : ℝ} (hu : 0 ≤ u) {B : ℝ → E} {z : E} {w : F}
    (h : HasDerivWithinAt (fun v => Q v (B u)) w (Set.Ici u) u)
    (h' : HasDerivAt B z u) :
    HasDerivWithinAt (fun v => Q v (B v)) (Q u z + w) (Set.Ici u) u := by
  have hx := (hasDerivWithinAt_iff_tendsto_slope.mp
    (h'.hasDerivWithinAt (s := Set.Ici u)))
  have hs : Set.Ici u \ {u} ⊆ Set.Ici 0 :=
    Set.Subset.trans Set.diff_subset (Set.Ici_subset_Ici.mpr hu)
  have hQ := orbit_apply_tendsto Q hB hC hu (nhdsWithin_mono _ hs) hx
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine (hQ.add (hasDerivWithinAt_iff_tendsto_slope.mp h)).congr' ?_
  exact Eventually.of_forall fun v => by
    simp only [slope_def_module, ContinuousLinearMap.map_smul_of_tower, map_sub,
      ← smul_add, sub_add_sub_cancel]

omit hB hC in
theorem orbit_ambient_derivative (L : E →L[ℂ] E) (A : E) (u : ℝ) :
    HasDerivAt (fun v => ambientExp L v A) (L (ambientExp L u A)) u := by
  let ev := (ContinuousLinearMap.apply ℂ E A).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' L u)

omit hB hC in
theorem orbit_reverse_derivative (L : E →L[ℂ] E) (A : E) (t u : ℝ) :
    HasDerivAt (fun v => ambientExp L (t-v) A) (-L (ambientExp L (t-u) A)) u := by
  have h := (orbit_ambient_derivative L A (t-u)).scomp u ((hasDerivAt_id u).const_sub t)
  simpa only [Function.comp_def, id, neg_smul, one_smul] using h

end StationaryStates.Common
