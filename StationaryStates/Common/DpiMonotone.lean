import StationaryStates.Common.DpiMaximum
import StationaryStates.Common.UcpPredual

/-! Data processing for faithful states in arbitrary finite dimensions.
Only trace duality on the two states and the Schwarz inequality for
the observable map are needed. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (σ γ : Density ι)

variable {κ : Type} [Fintype κ] [DecidableEq κ] (ρ η : Density κ)
    (T : Obs κ → Obs ι)
    (hσT : ∀ A, (σ.mat * T A).trace = (ρ.mat * A).trace)
    (hγT : ∀ A, (γ.mat * T A).trace = (η.mat * A).trace)
    (hstar : ∀ A, (T A)ᴴ = T Aᴴ)
    (hsch : ∀ A, (T A)ᴴ * T A ≤ T (Aᴴ * A))

theorem dpiDensity_mono {A B : Obs ι} (hab : A ≤ B) :
    (σ.mat * A).trace.re ≤ (σ.mat * B).trace.re := by
  have h := (Complex.nonneg_iff.mp
    (posSemidef_trace_product σ.positive (sub_nonneg.mpr hab).posSemidef)).1
  rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at h

omit [DecidableEq κ] in
include hσT hγT hstar hsch in
theorem dpiTrial_mono {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (X : Obs κ) :
    dpiTrial ρ η t X ≤ dpiTrial σ γ t (T X) := by
  have hL := dpiDensity_mono σ (hsch Xᴴ)
  rw [← hstar, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    hσT] at hL
  have hR := dpiDensity_mono γ (hsch X)
  rw [hγT] at hR
  rw [dpiTrial, dpiTrial, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_sub, hstar, hσT, hγT, ← hstar]
  exact sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left hL ht.1)
    (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr ht.2))) _

include hσT hγT hstar hsch in
theorem dpiWeight_mono (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef)
    (hρ : ρ.mat.PosDef) (hη : η.mat.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dpiWeight ρ η t ≤ dpiWeight σ γ t := by
  obtain ⟨X,hX⟩ := (dpiWeight_max ρ η hρ hη ht).1
  rw [← hX]
  exact (dpiTrial_mono σ γ ρ η T hσT hγT hstar hsch ht X).trans
    ((dpiWeight_max σ γ hσ hγ ht).2 ⟨T X, rfl⟩)

include hσT hγT hstar hsch in
theorem relativeEntropy_dpi (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef)
    (hρ : ρ.mat.PosDef) (hη : η.mat.PosDef) :
    relativeEntropy ρ η ≤ relativeEntropy σ γ := by
  rw [← dpiWeight_integral ρ η hρ hη, ← dpiWeight_integral σ γ hσ hγ]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact dpiWeight_continuous ρ η hρ hη
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact dpiWeight_continuous σ γ hσ hγ
  · exact fun _ ht => mul_le_mul_of_nonneg_left
      (dpiWeight_mono σ γ ρ η T hσT hγT hstar hsch hσ hγ hρ hη ht) (sub_nonneg.mpr ht.2)

end StationaryStates.Common
