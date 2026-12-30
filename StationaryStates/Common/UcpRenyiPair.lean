import StationaryStates.Common.UcpRenyi

/-! Cauchy–Schwarz in the Gibbs inner product and the exact centered
second moment. These estimates apply to every faithful reference density. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

theorem core_pair_sq {E : Type} [AddCommGroup E] [Module ℂ E]
    (p : InnerProductSpace.Core ℂ E) (x y : E) :
    ‖p.inner x y‖ ^ 2 ≤ (p.inner x x).re * (p.inner y y).re := by
  letI : NormedAddCommGroup E := p.toNormedAddCommGroup
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore p.toCore
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2
  rw [mul_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ) x, ← inner_self_eq_norm_sq (𝕜 := ℂ) y] at h
  exact h

variable {ι : Type} [Fintype ι] [DecidableEq ι] (γ : Density ι) (hγ : γ.mat.PosDef)

theorem kmsForm_one_one : kmsForm γ 1 1 = 1 := by
  rw [kmsForm_one_left, Matrix.mul_one, γ.normalized]

theorem kmsForm_center (X : Obs ι) (hx : kmsForm γ 1 X = 1) :
    (kmsForm γ (X - 1) (X - 1)).re = (kmsForm γ X X).re - 1 := by
  have hx' : kmsForm γ X 1 = 1 := by rw [← kmsForm_conj, hx, star_one]
  have h : kmsForm γ (X - 1) (X - 1) =
      (kmsForm γ X X - kmsForm γ 1 X) - (kmsForm γ X 1 - kmsForm γ 1 1) := by
    simp only [kmsForm, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [h, hx, hx', kmsForm_one_one, sub_self, sub_zero, Complex.sub_re, Complex.one_re]

include hγ

theorem kmsForm_pair_sq (X Y : Obs ι) :
    ‖kmsForm γ X Y‖ ^ 2 ≤ (kmsForm γ X X).re * (kmsForm γ Y Y).re := by
  obtain ⟨p,hp⟩ := kmsForm_isInnerProduct γ hγ
  have h := core_pair_sq p X Y
  rwa [hp] at h

theorem renyiMoment_ge_one (ρ : Density ι) : 1 ≤ renyiMoment γ ρ.mat := by
  have h := kmsForm_pair_sq γ hγ 1 (renyiLift γ ρ.mat)
  rwa [renyiLift_one_pair γ hγ, norm_one, one_pow, kmsForm_one_one, Complex.one_re,
    one_mul, renyiLift_pair γ hγ] at h

theorem renyiTwo_exp (ρ : Density ι) :
    Real.exp (renyiTwo γ ρ.mat) = renyiMoment γ ρ.mat := by
  rw [renyiTwo_eq_log, Real.exp_log (zero_lt_one.trans_le (renyiMoment_ge_one γ hγ ρ))]

theorem renyiTwo_nonneg (ρ : Density ι) : 0 ≤ renyiTwo γ ρ.mat := by
  rw [renyiTwo_eq_log]
  exact Real.log_nonneg (renyiMoment_ge_one γ hγ ρ)

theorem renyiTwo_center (ρ : Density ι) :
    (kmsForm γ (renyiLift γ ρ.mat - 1) (renyiLift γ ρ.mat - 1)).re =
      Real.exp (renyiTwo γ ρ.mat) - 1 := by
  rw [kmsForm_center γ _ (renyiLift_one_pair γ hγ ρ), renyiLift_pair γ hγ, renyiTwo_exp γ hγ]

end StationaryStates.Common
