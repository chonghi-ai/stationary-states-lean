import StationaryStates.Common.OrbitCompact
import StationaryStates.Common.MixingConclusion

/-! B Corollary 2.2. The scalar time average defines a state. No
norm continuity of the dual trajectory is used. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped ComplexOrder

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

include hp in
theorem quasiOrbit_integrable (ν : QuasiLocal d q →L[ℂ] ℂ) (A : QuasiLocal d q)
    {u : ℝ} (hu : 0 ≤ u) : IntervalIntegrable (fun s => ν (P s A)) volume 0 u :=
  ContinuousOn.intervalIntegrable_of_Icc hu
    ((quasiFlow_test_uniform hp ν A).continuousOn.mono Set.Icc_subset_Ici_self)

def quasiCesaroLinear (u : ℝ) (hu : 0 < u) (ν : QuasiLocal d q →L[ℂ] ℂ) :
    QuasiLocal d q →ₗ[ℂ] ℂ where
  toFun A := u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A))
  map_add' A B := by
    simp only [map_add]
    rw [intervalIntegral.integral_add (quasiOrbit_integrable hp ν A hu.le)
      (quasiOrbit_integrable hp ν B hu.le),smul_add]
  map_smul' c A := by
    simp only [map_smul,RingHom.id_apply]
    rw [intervalIntegral.integral_smul,smul_comm]

def quasiCesaro (u : ℝ) : QuasiLocal d q →L[ℂ] ℂ :=
  if hu : 0 < u then (quasiCesaroLinear hp u hu ν).mkContinuous 1 (by
    intro A
    have h : ‖∫ s in (0 : ℝ)..u, ν (P s A)‖ ≤ ‖A‖ * |u-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hu.le] at ht
      exact (hν.evolve hp ht.1.le).apply_le A
    change ‖u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),one_mul]
    rw [sub_zero,abs_of_pos hu,mul_comm] at h
    exact (inv_mul_le_iff₀ hu).mpr h)
  else ν

theorem quasiCesaro_apply (A : QuasiLocal d q) {u : ℝ} (hu : 0 < u) :
    quasiCesaro hp hν u A = u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A)) := by
  rw [quasiCesaro,dif_pos hu]
  rfl

theorem quasiCesaro_state (u : ℝ) : QuasiState (quasiCesaro hp hν u) := by
  by_cases hu : 0 < u
  · constructor
    · have he : (∫ s in (0 : ℝ)..u, ν (P s 1)) = ∫ _ in (0 : ℝ)..u, (1 : ℂ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hu.le]
        exact fun s hs => (hν.evolve hp hs.1).1
      rw [quasiCesaro_apply hp hν _ hu, he, intervalIntegral.integral_const,sub_zero,
        smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
    · intro A
      rw [quasiCesaro_apply hp hν _ hu]
      apply smul_nonneg (inv_nonneg.mpr hu.le)
      have hi := quasiOrbit_integrable hp ν (star A * A) hu.le
      apply Complex.nonneg_iff.mpr
      constructor
      · change 0 ≤ Complex.reCLM (∫ t in (0 : ℝ)..u, ν (P t (star A * A)))
        rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
        exact intervalIntegral.integral_nonneg hu.le fun _ hs =>
          (Complex.nonneg_iff.mp ((hν.evolve hp hs.1).2 A)).1
      · change 0 = Complex.imCLM (∫ t in (0 : ℝ)..u, ν (P t (star A * A)))
        symm
        rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
          (by simp)
        rw [Set.uIcc_of_le hu.le]
        exact fun _ hs => (Complex.nonneg_iff.mp ((hν.evolve hp hs.1).2 A)).2.symm
  · rw [quasiCesaro,dif_neg hu]
    exact hν

end StationaryStates.Common
