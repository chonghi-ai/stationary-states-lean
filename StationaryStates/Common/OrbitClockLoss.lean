import StationaryStates.Common.OrbitNestedRate
import StationaryStates.Common.PinskerLoss

/-! B Sections 6.2–6.4. The clock case uses the entropy of a single
updated density and its second-moment bound. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hf : SiteTranslates F)
    (hF : ∀ x a, (F x a).IsHermitian) (θ : ℝ) (hθ : 0 ≤ θ)
    {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    (ρ : Density (Config D q)) (hρ : ρ.mat.PosDef)

theorem clock_loss_step {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ τ : Density ι) (hρ : ρ.mat.PosDef) (Y : Obs ι) (hy : Y.PosSemidef)
    {e : ℝ} (he : relativeEntropy τ ρ ≤ e) :
    (Y * (ρ.mat - τ.mat)).trace.re ≤
      min (Real.sqrt 2 * hsNorm (Y * CFC.sqrt ρ.mat) * Real.sqrt e)
        (1 * hsNorm (Y * CFC.sqrt ρ.mat)) := by
  refine le_min ((proposition46 ρ τ hρ Y hy).trans ?_) ?_
  · rw [Real.sqrt_mul zero_le_two,mul_comm (Real.sqrt 2) (hsNorm _),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)) (hsNorm_nonneg (Y * CFC.sqrt ρ.mat))
  · have h₁ : hsNorm (CFC.sqrt ρ.mat) ≤ 1 := by
      simpa only [one_mul,norm_one] using hsNorm_sqrt_density ρ (1 : Obs ι)
    have h₂ := hsNorm_trace_pair (Y * CFC.sqrt ρ.mat) (CFC.sqrt ρ.mat)
    rw [mul_assoc,CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg] at h₂
    rw [mul_sub,trace_sub,Complex.sub_re,one_mul]
    exact (sub_le_self _ (Complex.nonneg_iff.mp (posSemidef_trace_product hy τ.positive)).1).trans
      ((Complex.re_le_norm _).trans (h₂.trans (mul_le_of_le_one_right (hsNorm_nonneg _) h₁)))

include hβ hθ hF

include hx hρ in
theorem clock_nested_small :
    let H := boxHamiltonian D q Φ
    let hH := boxHamiltonian_hermitian D q Φ hΦ
    matrixTraceNorm (clockPreDiff β κ hκ H hH (outerSpin F hx) θ ρ.mat) ≤
      Real.sqrt (2 * nestedEntropy (clockSystem q β κ hκ Φ hΦ F θ) β Φ D ρ x) := by
  intro H hH
  let S := outerSpin F hx
  have hs : ∀ a, (S a).IsHermitian := fun a => regionEmbed_hermitian _ q _ (hF x a)
  have hu := update_cost (timeGen_dual β κ hκ H hH S) (timeGen_gk β κ hκ H hH S)
    ρ _ hρ (boxGibbs_faithful β H hH) (timePreGen_stationary _ _ _ _ _ _ hs)
    (fun σ hσ => (observableRate_dual σ _ (timeGen_dual β κ hκ H hH S)).symm ▸
      timeEntropy_nonneg β κ hβ hκ H hH S hs σ hσ) hθ
  rw [clock_nested_eq β κ hκ Φ hΦ F θ hx ρ]
  apply Real.le_sqrt_of_sq_le
  have hb := hu.2
  rw [gkDensity_mat _ _ _ hθ] at hb
  exact hb

theorem clock_layer_loss :
    FiniteLayerLoss (clockSystem q β κ hκ Φ hΦ F θ) β Φ (Real.sqrt 2) 1 := by
  intro D x hx ρ hρ Y hy
  let H := boxHamiltonian D q Φ
  let hH := boxHamiltonian_hermitian D q Φ hΦ
  let S := outerSpin F hx
  have hs : ∀ a, (S a).IsHermitian := fun a => regionEmbed_hermitian _ q _ (hF x a)
  have hd := timeGen_dual β κ hκ H hH S
  have hg := timeGen_gk β κ hκ H hH S
  have hu := update_cost hd hg ρ _ hρ (boxGibbs_faithful β H hH)
    (timePreGen_stationary _ _ _ _ _ _ hs) (fun σ hσ => by
      rw [observableRate_dual σ _ hd]
      exact timeEntropy_nonneg β κ hβ hκ H hH S hs σ hσ) hθ
  have hm := clock_loss_step ρ (gkDensity hd hg ρ θ) hρ Y hy hu.1
  rw [gkDensity_mat _ _ _ hθ] at hm
  rw [site_clock_self β κ hκ Φ hΦ F θ hx,← clockDiff_dual β κ hκ H hH S θ,
    Matrix.trace_mul_comm _ Y,clock_nested_eq β κ hκ Φ hΦ F θ hx ρ,
    clockPreDiff,LinearMap.sub_apply,LinearMap.id_apply,← Complex.neg_re,← trace_neg,
    ← mul_neg,neg_sub]
  exact hm

end StationaryStates.Common
