import StationaryStates.Common.UcpBalanceVariational

/-! An entropy comparison from a bound on changes of local expectation
values. The logarithmic cost of the discarded sites is paid twice. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {S : Type} [DecidableEq S] {q : ℕ} [NeZero q] {D Y : Finset S} (h : D ⊆ Y)
    (ρ σ : Density (Config Y q)) {δ : ℝ}

def balanceDiscrepancy (δ : ℝ) : Prop :=
  ∀ A : LocalObs D q, ‖(σ.mat * regionEmbed h q A).trace - (ρ.mat * regionEmbed h q A).trace‖ ≤
    δ * ‖A‖

theorem balanceDiscrepancy.log (hδ : 0 ≤ δ) (hc : balanceDiscrepancy h ρ σ δ) :
    let B := regionEmbed h q (cfc Real.log (balanceRef (restrictState h ρ)))
    (ρ.mat * B).trace.re - (σ.mat * B).trace.re ≤ δ * (Real.log (Fintype.card (Config D q) : ℝ)/2) := by
  intro B
  have hm := balanceRef_log_norm (restrictState h ρ)
  have ha := (hc _).trans (mul_le_mul_of_nonneg_left hm hδ)
  rw [map_sub,← Complex.coe_smul,map_smul,map_one,Complex.coe_smul,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_one,trace_smul,trace_smul,ρ.normalized,σ.normalized,
    sub_sub_sub_cancel_right, norm_sub_rev] at ha
  exact (show _ ≤ _ from Complex.re_le_norm
    ((ρ.mat * B).trace - (σ.mat * B).trace)).trans ha

theorem balance_entropy_bound (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef)
    (hδ : 0 ≤ δ) (hc : balanceDiscrepancy h ρ σ δ) :
    densityLogMean ρ - densityLogMean σ ≤ 2 * ((Y \ D).card : ℝ) * Real.log q +
      δ * (D.card * Real.log q / 2) + Real.log 2 := by
  have h1 := balance_marginal_upper h ρ hρ
  have h2 := balance_marginal_lower h ρ σ hσ
  have h3 := balanceDiscrepancy.log h ρ σ hδ hc
  simp only [Config,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,
    Real.log_pow] at h1 h2 h3
  linarith only [h1,h2,h3]

end StationaryStates.Common
