import StationaryStates.Common.KMSPositive
import StationaryStates.Common.WeightedDissipation
import StationaryStates.Common.SpectralTransfer

/-! The KMS quadratic form of the finite generator is real and nonpositive.
The ordinary weighted trace is used only to control eigenvalues. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {V : κ → Obs ι} {K : Obs ι}

/-- All inner product axioms are proved for the original pairing. -/
theorem kmsForm_isInnerProduct (γ : Density ι) (hγ : γ.mat.PosDef) :
    ∃ p : InnerProductSpace.Core ℂ (Obs ι), p.inner = kmsForm γ := by
  refine ⟨{ inner := kmsForm γ
            conj_inner_symm := fun X Y => kmsForm_conj γ Y X
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_
            definite := ?_ }, rfl⟩
  · intro X
    change 0 ≤ (kmsForm γ X X).re
    by_cases hX : X = 0
    · simp [hX, kmsForm]
    exact (kmsForm_pos γ hγ hX).le
  · intro X Y Z
    simp only [kmsForm, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]
  · intro X Y c
    simp only [kmsForm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.star_def]
  · intro X hx
    by_contra hn
    have hp := kmsForm_pos γ hγ hn
    rw [hx, Complex.zero_re] at hp
    exact lt_irrefl _ hp

/-- Reality needs neither the drift equation nor faithfulness. -/
theorem genMap_kms_im (γ : Density ι)
    (hv : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hk : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (A : Obs ι) :
    (kmsForm γ A (genMap V K A)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  exact (kmsForm_conj γ A (genMap V K A)).trans (genMap_kms γ hv hk A A).symm

/-- Test a real eigenvalue in the ordinary weighted trace. The nonzero
eigenvector has strictly positive squared length for this trace. -/
theorem genMap_realEigenvalue_nonpos (γ : Density ι) (hγ : γ.mat.PosDef)
    (hv : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hk : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (hd : DriftEq V K)
    (r : ℝ) (A : Obs ι) (ha : A ≠ 0) (he : genMap V K A = (r : ℂ) • A) :
    r ≤ 0 := by
  have hw := weightedTrace_dissipation γ hv hk hd A
  rw [he, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at hw
  exact le_of_not_gt fun hr => (not_lt_of_ge hw) (mul_pos hr (weightedTrace_pos γ hγ ha))

/-- In ComplexOrder this says both that the imaginary part vanishes and
that the real part is nonpositive, for every complex matrix. -/
theorem genMap_kms_nonpos (γ : Density ι) (hγ : γ.mat.PosDef)
    (hv : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hk : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (hd : DriftEq V K) (A : Obs ι) :
    kmsForm γ A (genMap V K A) ≤ 0 := by
  obtain ⟨p, hp⟩ := kmsForm_isInnerProduct γ hγ
  refine Complex.nonpos_iff.mpr ⟨?_, genMap_kms_im γ hv hk A⟩
  rw [← hp]
  refine core_re_nonpos_of_eigenvectors p (genMap V K) ?_
    (genMap_realEigenvalue_nonpos γ hγ hv hk hd) A
  rw [hp]
  exact genMap_kms γ hv hk

end StationaryStates.Common
