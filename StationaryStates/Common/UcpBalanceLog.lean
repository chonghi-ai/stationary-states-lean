import StationaryStates.Common.UcpBalanceReference
import StationaryStates.Common.DpiLog

/-! The centered logarithm of the reference is a test of norm at most
half the logarithm of the dimension. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ρ : Density ι)

theorem balanceRef_spectrum {x : ℝ} (hx : x ∈ spectrum ℝ (balanceRef ρ)) :
    (Fintype.card ι : ℝ)⁻¹ ≤ x ∧ x ≤ 1 := by
  obtain ⟨_,hl,hu⟩ := balanceRef_window ρ
  have ha := (balanceRef_posDef ρ).isHermitian.isSelfAdjoint
  rw [← cfc_id ℝ _ ha,← Algebra.algebraMap_eq_smul_one,
    ← cfc_const _ (balanceRef ρ) ha] at hl
  have hm : cfc (id : ℝ → ℝ) (balanceRef ρ) ≤ cfc (fun _ : ℝ => 1) (balanceRef ρ) := by
    rwa [cfc_id ℝ _ ha,cfc_const 1 _ ha,map_one]
  exact ⟨(cfc_le_iff _ _ _ continuousOn_const continuousOn_id ha).mp hl x hx,
    (cfc_le_iff _ _ _ continuousOn_id continuousOn_const ha).mp hm x hx⟩

theorem balanceRef_log_norm :
    let b := Real.log (Fintype.card ι : ℝ)
    ‖cfc Real.log (balanceRef ρ) - (-b/2) • (1 : Obs ι)‖ ≤ b/2 := by
  intro b
  have hb : 0 ≤ b := Real.log_nonneg (by exact_mod_cast
    (Fintype.card_pos : 1 ≤ Fintype.card ι))
  have hp : 0 < (Fintype.card ι : ℝ)⁻¹ := by positivity
  have ha := (balanceRef_posDef ρ).isHermitian
  have hlog : ContinuousOn Real.log (spectrum ℝ (balanceRef ρ)) :=
    Real.continuousOn_log.mono fun _ hx => (hp.trans_le (balanceRef_spectrum ρ hx).1).ne'
  rw [← Algebra.algebraMap_eq_smul_one,← cfc_const _ _ ha.isSelfAdjoint,
    ← cfc_sub _ _ _ hlog continuousOn_const]
  refine matrix_cfc_norm _ ha _ (by positivity) fun x hx => ?_
  obtain ⟨hl,hu⟩ := balanceRef_spectrum ρ hx
  have hm : -b ≤ Real.log x := by simpa only [Real.log_inv] using Real.log_le_log hp hl
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hm,Real.log_nonpos (hp.le.trans hl) hu]

theorem balanceRef_normalize_log :
    ∃ (τ : Density ι) (Z : ℝ), 0 < Z ∧ Z ≤ 2 ∧ τ.mat.PosDef ∧
      cfc Real.log τ.mat = -Real.log Z • (1 : Obs ι) + cfc Real.log (balanceRef ρ) := by
  obtain ⟨τ,Z,hZ,h2,hτ,h⟩ := balanceRef_normalize ρ
  refine ⟨τ,Z,hZ,h2,hτ,?_⟩
  rw [h,cfcLog_smul _ (balanceRef_posDef ρ) _ (inv_pos.mpr hZ),Real.log_inv]

end StationaryStates.Common
