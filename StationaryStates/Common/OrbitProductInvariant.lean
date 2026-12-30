import StationaryStates.Common.OrbitProductState

/-! Translation-invariant initial states exist independently of any
thermal or sampler hypotheses. -/
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} [NeZero q] (i : Fin q)

theorem constantSpin_quasiState (d : ℕ) : QuasiState (constantSpinState i d) := by
  let ν := constantSpinState i d
  constructor
  · have h := constantSpin_box (d := d) i 0 1
    rwa [map_one, Matrix.one_apply_eq] at h
  · intro B
    have hc : IsClosed {A | 0 ≤ ν (star A * A)} :=
      isClosed_le continuous_const (ν.continuous.comp (continuous_id.star.mul continuous_id))
    refine hc.closure_subset_iff.mpr ?_ ((quasiInclusion_dense d q) B)
    rintro _ ⟨_,⟨n,rfl⟩,A,rfl⟩
    change 0 ≤ constantSpinState i d (star (quasiInclusion d q n A) * quasiInclusion d q n A)
    rw [← map_star, ← map_mul, constantSpin_box]
    exact (Matrix.posSemidef_conjTranspose_mul_self A).diag_nonneg

theorem constantSpin_invariant (d : ℕ) : QuasiInvariant (constantSpinState i d) := by
  let ν := constantSpinState i d
  intro v B
  have he : ν.comp (latticeShift (quasiInclusion d q) v) = ν := by
    apply denseBoxes_ext (quasiInclusion d q) (quasiInclusion_dense d q)
    intro n A
    unfold ν
    rw [ContinuousLinearMap.comp_apply, constantSpin_box,
      ← regionToAmbient_box (quasiInclusion d q) quasiInclusion_comp n A,
      latticeShift_region _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),
      constantSpin_region]
    rfl
  exact DFunLike.congr_fun he B

theorem quasiState_invariant_exists (d q : ℕ) [NeZero q] :
    ∃ ν : QuasiLocal d q →L[ℂ] ℂ, QuasiState ν ∧ QuasiInvariant ν :=
  ⟨constantSpinState 0 d, constantSpin_quasiState 0 d, constantSpin_invariant 0 d⟩

end StationaryStates.Common
