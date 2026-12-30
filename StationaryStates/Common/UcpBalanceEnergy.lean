import StationaryStates.Common.UcpBalanceEntropy
import StationaryStates.Common.UcpLayerEnergy
import StationaryStates.Common.OrbitGibbsLog
import StationaryStates.Common.TraceDuality

/-! A Lemma 7.3, energy comparison and the combined finite-volume bound. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem balance_gibbs_relative (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) (ρ : Density ι) :
    relativeEntropy ρ (boxGibbs β H hH) =
      densityLogMean ρ + β * (ρ.mat * H).trace.re + Real.log (gibbsZ β hH.eigenvalues) := by
  rw [relativeEntropy,entropyX,boxGibbs_log,densityLogMean,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_sub,trace_smul,trace_smul,
    ρ.normalized,Complex.real_smul,Complex.real_smul,mul_one,Complex.sub_re,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_re]
  ring

variable {d q : ℕ} [NeZero q] (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} (h : D ⊆ Y)
    (ρ σ : Density (Config Y q)) {δ S : ℝ}

theorem balance_energy_bound (h0 : Φ ∅ = 0) (hS : SiteStrength Φ S)
    (hδ : 0 ≤ δ) (hc : balanceDiscrepancy h ρ σ δ) :
    (ρ.mat * boxHamiltonian Y q Φ).trace.re - (σ.mat * boxHamiltonian Y q Φ).trace.re ≤
      δ * (D.card * S) + 2 * ((Y \ D).card : ℝ) * S := by
  let B := nestedEnergy Φ h
  have hb := layerEnergy_norm Φ h hS
  have hx := (hc _).trans (mul_le_mul_of_nonneg_left
    (boxHamiltonian_incidence Φ D (NeZero.pos q) h0 hS) hδ)
  rw [norm_sub_rev] at hx
  have hd := (Complex.re_le_norm _).trans hx
  have he := (Complex.re_le_norm
    ((ρ.mat * B).trace - (σ.mat * B).trace)).trans ((norm_sub_le _ _).trans
      (add_le_add ((density_trace_bound ρ _).trans hb) ((density_trace_bound σ _).trans hb)))
  rw [Complex.sub_re] at hd
  unfold B nestedEnergy at he
  rw [Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,
    Complex.sub_re] at he
  linarith only [hd,he]

def balanceAllowance (q N r : ℕ) (β S δ : ℝ) : ℝ :=
  2 * (r:ℝ) * (Real.log q + β*S) + δ * N * (Real.log q/2 + β*S) + Real.log 2

theorem balance_relative_bound (hβ : 0 ≤ β) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (h0 : Φ ∅ = 0) (hS : SiteStrength Φ S) (hS₀ : 0 ≤ S)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) (hδ : 0 ≤ δ) (hc : balanceDiscrepancy h ρ σ δ) :
    let γ := boxGibbs β (boxHamiltonian Y q Φ) (boxHamiltonian_hermitian Y q Φ hΦ)
    relativeEntropy ρ γ - relativeEntropy σ γ ≤ balanceAllowance q Y.card (Y \ D).card β S δ := by
  dsimp only
  rw [balance_gibbs_relative,balance_gibbs_relative,balanceAllowance]
  have hq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (NeZero.pos q : 1 ≤ q))
  have hu := mul_le_mul_of_nonneg_left (balance_energy_bound Φ h ρ σ h0 hS hδ hc) hβ
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card h)) hδ) (by positivity : 0 ≤ Real.log q/2 + β*S)
  linarith only [hu,hv,balance_entropy_bound h ρ σ hρ hσ hδ hc]

end StationaryStates.Common
