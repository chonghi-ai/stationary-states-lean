import StationaryStates.Common.DpiTrial

/-! Attainment of the variational expression for every point of the
closed interval, including t = 0 and t = 1. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (σ γ : Density ι)

theorem pinskerMix_surjective (U V : unitary (Obs ι)) :
    Function.Surjective (pinskerMix U V) := by
  intro W
  refine ⟨(U : Obs ι)*W*(V : Obs ι)ᴴ, ?_⟩
  have hu : (U : Obs ι)ᴴ * (U : Obs ι) = 1 := U.property.1
  have hv : (V : Obs ι)ᴴ * (V : Obs ι) = 1 := V.property.1
  simp only [pinskerMix, Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem dpiWeight_max (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (dpiTrial σ γ t)) (dpiWeight σ γ t) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let V := hγ.isHermitian.eigenvectorUnitary
  let M := pinskerMix U V
  let x := hσ.isHermitian.eigenvalues
  let y := hγ.isHermitian.eigenvalues
  let W : Obs ι := Matrix.of fun i j =>
    (((x i-y j)/dpiLine (x i) (y j) t : ℝ) : ℂ) * M 1 i j
  constructor
  · obtain ⟨X,hX⟩ := pinskerMix_surjective U V W
    refine ⟨X, ?_⟩
    rw [dpiTrial_sum, dpiWeight]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change dpiGain (x i) (y j) t (M 1 i j) (pinskerMix U V X i j) = _
    rw [hX]
    exact dpiGain_max (hσ.eigenvalues_pos i) (hγ.eigenvalues_pos j) ht (M 1 i j)
  · rintro _ ⟨X,rfl⟩
    rw [dpiTrial_sum, dpiWeight]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      dpiGain_le (hσ.eigenvalues_pos i) (hγ.eigenvalues_pos j) ht (M 1 i j) (M X i j)

end StationaryStates.Common
