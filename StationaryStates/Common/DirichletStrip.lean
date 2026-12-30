import StationaryStates.Common.DirichletEnergy
import StationaryStates.Common.UcpDefect

/-! A Lemma 5.2. Both integrability statements and the closed-interval
identity, with no use of the convolution at either singular endpoint. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable [Nonempty ι] (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : Obs ι) (σ : Density ι) (hσ : σ.mat.PosDef)

include hβ hκ hσ in
theorem lemma52_point {s : ℝ} (hs : |s| < 1/2) :
    let γ := (boxGibbs β H hH).mat
    let f := fun u => entropyQ β s u *
      hsSquared (weightedDefect σ.mat γ s (boxJump 0 κ u H S))
    Integrable f volume ∧ (∫ u, f u) = (epStrip σ.mat (jumpGap H hH)
      (epComm κ H hH S (entropyX σ.mat γ)) β s).re := by
  dsimp only
  simp only [weightedDefect_sq _ _ hσ, thermal_signal β κ hκ H hH]
  exact epStrip_eq σ.mat (jumpGap H hH)
    (epComm κ H hH S (entropyX σ.mat (boxGibbs β H hH).mat)) hβ hs

include hβ hκ hσ in
theorem lemma52_inner {s : ℝ} (hs : |s| < 1/2) :
    let γ := (boxGibbs β H hH).mat
    Integrable (fun u => entropyQ β s u *
      hsSquared (weightedDefect σ.mat γ s (boxJump 0 κ u H S))) volume :=
  (lemma52_point β κ hβ hκ H hH S σ hσ hs).1

include hβ hκ hσ in
theorem lemma52_integral :
    let γ := (boxGibbs β H hH).mat
    let g := fun s => ∫ u, entropyQ β s u *
      hsSquared (weightedDefect σ.mat γ s (boxJump 0 κ u H S))
    IntervalIntegrable g volume (-(1/2):ℝ) (1/2) ∧
    (∫ s in (-(1/2):ℝ)..1/2, g s) = ∫ s in (-(1/2):ℝ)..1/2,
      (epStrip σ.mat (jumpGap H hH) (epComm κ H hH S (entropyX σ.mat γ)) β s).re := by
  intro γ g
  let C := epComm κ H hH S (entropyX σ.mat γ)
  let R := fun s => (epStrip σ.mat (jumpGap H hH) C β s).re
  have hc : Continuous R := Complex.continuous_re.comp
    (epStrip_continuous σ.mat (jumpGap H hH) C hσ β)
  have hae : g =ᵐ[volume.restrict (Set.uIoc (-(1/2):ℝ) (1/2))] R := by
    rw [Set.uIoc_of_le (by norm_num)]
    have ha : ∀ᵐ x : ℝ ∂volume, x ≠ 1/2 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ha] with s hs hx
    exact (lemma52_point β κ hβ hκ H hH S σ hσ (s := s)
      (abs_lt.mpr ⟨hs.1,lt_of_le_of_ne hs.2 hx⟩)).2
  exact ⟨(hc.intervalIntegrable _ _).congr_ae hae.symm,
    intervalIntegral.integral_congr_ae_restrict hae⟩

include hβ hκ hσ in
theorem lemma52_outer :
    let γ := (boxGibbs β H hH).mat
    IntervalIntegrable (fun s => ∫ u, entropyQ β s u *
      hsSquared (weightedDefect σ.mat γ s (boxJump 0 κ u H S))) volume (-(1/2):ℝ) (1/2) :=
  (lemma52_integral β κ hβ hκ H hH S σ hσ).1

end StationaryStates.Common
