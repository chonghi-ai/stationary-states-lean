import StationaryStates.Common.UcpRenyiDifferential

/-! The differential and exponential forms of order-two contraction for
a finite semigroup. The transfer uses only the stated form comparison and
the Lindblad contraction hypothesis. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] (γ : Density ι) (hγ : γ.mat.PosDef)
    (L P : Obs ι →ₗ[ℂ] Obs ι)
    (hs : ∀ X, P (CFC.sqrt γ.mat * X * CFC.sqrt γ.mat) =
      CFC.sqrt γ.mat * L X * CFC.sqrt γ.mat)
    (k : ℝ)

def RenyiContraction (γ : Density ι) (P : Obs ι →ₗ[ℂ] Obs ι) (k : ℝ) : Prop :=
  ∀ (ρ : Density ι) (t : ℝ), 0 ≤ t →
    renyiTwo γ (opExp t P ρ.mat) ≤ Real.exp (-k*t) * renyiTwo γ ρ.mat

include hγ hs

theorem renyi_initial_inequality (hc : RenyiContraction γ P k) (ρ : Density ι) :
    k * renyiMoment γ ρ.mat * renyiTwo γ ρ.mat ≤ 2 * kmsDirichlet γ L (renyiLift γ ρ.mat) := by
  have hd := renyiTwo_deriv γ hγ L P hs ρ.mat 0 ρ (by rw [opExp_zero, LinearMap.id_apply])
  have he := exp_decay_deriv_zero (k := k) hd (fun t ht => by
    rw [opExp_zero, LinearMap.id_apply]
    exact hc ρ t ht)
  rw [opExp_zero, LinearMap.id_apply, div_le_iff₀
    (zero_lt_one.trans_le (renyiMoment_ge_one γ hγ ρ))] at he
  linarith

theorem renyi_contraction_of_form (hd : IsTraceDual L P) (hg : GKForm L)
    (hf : ∀ ρ : Density ι, k * renyiMoment γ ρ.mat * renyiTwo γ ρ.mat ≤
      2 * kmsDirichlet γ L (renyiLift γ ρ.mat)) : RenyiContraction γ P k := by
  intro ρ t ht
  have h := exp_decay_of_deriv (fun u => renyiTwo γ (opExp u P ρ.mat)) k
  rw [opExp_zero, LinearMap.id_apply] at h
  refine h ?_ t ht
  intro u hu
  obtain ⟨σ,hσ⟩ := gkFlow_density hd hg hu ρ
  refine ⟨_, renyiTwo_deriv γ hγ L P hs ρ.mat u σ hσ, ?_⟩
  rw [← hσ, div_le_iff₀ (zero_lt_one.trans_le (renyiMoment_ge_one γ hγ σ))]
  linarith only [hf σ]

theorem renyi_contraction_transfer (G T : Obs ι →ₗ[ℂ] Obs ι)
    (hm : ∀ X, T (CFC.sqrt γ.mat * X * CFC.sqrt γ.mat) =
      CFC.sqrt γ.mat * G X * CFC.sqrt γ.mat) (hd : IsTraceDual G T) (hg : GKForm G)
    (a : ℝ) (ha : 0 ≤ a) (hform : ∀ X, a * kmsDirichlet γ L X ≤ kmsDirichlet γ G X)
    (hc : RenyiContraction γ P k) : RenyiContraction γ T (a*k) := by
  refine renyi_contraction_of_form γ hγ G T hm (a*k) hd hg ?_
  intro ρ
  have h1 := mul_le_mul_of_nonneg_left (renyi_initial_inequality γ hγ L P hs k hc ρ) ha
  have h2 := hform (renyiLift γ ρ.mat)
  linarith only [h1,h2]

end StationaryStates.Common
