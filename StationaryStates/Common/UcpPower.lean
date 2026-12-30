import StationaryStates.Common.UcpEntropy

/-! Powers in any spectral frame, and their real derivative for a faithful matrix. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrixCfc_diagonal (σ : Obs ι) (hσ : σ.IsHermitian) (f : ℝ → ℝ)
    (U : unitary (Obs ι)) (E : ι → ℝ)
    (h : basisChange U σ = diagonal (fun i => (E i : ℂ))) :
    basisChange U (cfc f σ) = diagonal (fun i => (f (E i) : ℂ)) := by
  let W := hσ.eigenvectorUnitary
  let Q := (U : Obs ι)ᴴ * (W : Obs ι)
  have hU : (U : Obs ι) * (U : Obs ι)ᴴ = 1 := U.property.2
  have hW : (W : Obs ι) * (W : Obs ι)ᴴ = 1 := W.property.2
  have hQ : Q * ((W : Obs ι)ᴴ * (U : Obs ι)) = 1 := by
    unfold Q
    rw [mul_assoc, ← mul_assoc (W : Obs ι), hW, one_mul]
    exact U.property.1
  have hcomm (A : Obs ι) : basisChange U A * Q = Q * basisChange W A := by
    unfold Q
    rw [basisChange_apply,basisChange_apply,mul_assoc _ (U : Obs ι),
      ← mul_assoc (U : Obs ι),hU,one_mul,mul_assoc (U : Obs ι)ᴴ (W : Obs ι),
      ← mul_assoc (W : Obs ι),← mul_assoc (W : Obs ι),hW,one_mul,mul_assoc]
  have hbase := hcomm σ
  rw [h,box_diagonal σ hσ] at hbase
  have hf : basisChange U (cfc f σ) * Q = diagonal (fun i => (f (E i) : ℂ)) * Q := by
    rw [hcomm,matrixCfc_basis σ hσ]
    ext i j
    have he := congrArg (fun A : Obs ι => A i j) hbase
    simp only [diagonal_mul,mul_diagonal] at he ⊢
    by_cases hz : Q i j = 0
    · simp [hz]
    have he' := Complex.ofReal_injective (mul_right_cancel₀ hz (he.trans (mul_comm _ _)))
    rw [he',mul_comm]
  simpa only [mul_assoc,hQ,mul_one] using
    congrArg (fun A : Obs ι => A * ((W : Obs ι)ᴴ * (U : Obs ι))) hf

theorem matrixPower_diagonal (σ : Obs ι) (hσ : σ.PosDef) (s : ℝ)
    (U : unitary (Obs ι)) (E : ι → ℝ)
    (h : basisChange U σ = diagonal (fun i => (E i : ℂ))) :
    basisChange U (matrixPower σ s) = diagonal (fun i => ((E i ^ s : ℝ) : ℂ)) :=
  matrixCfc_diagonal σ hσ.isHermitian _ U E h

theorem matrixPower_deriv (σ : Obs ι) (hσ : σ.PosDef) (s : ℝ) :
    HasDerivAt (matrixPower σ) (matrixPower σ s * cfc Real.log σ) s := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let E := hσ.isHermitian.eigenvalues
  let F : (ι → ℂ) →L[ℝ] Obs ι :=
    (((basisChange U).symm.toAlgEquiv.toLinearMap.comp
      (diagonalLinearMap ι ℂ ℂ)).restrictScalars ℝ).toContinuousLinearMap
  have hp (t : ℝ) : F (fun i => ((E i ^ t : ℝ) : ℂ)) = matrixPower σ t := by
    change (basisChange U).symm (diagonal (fun i => ((E i ^ t : ℝ) : ℂ))) = _
    rw [← matrixPower_basis σ hσ]
    exact (basisChange U).symm_apply_apply _
  have hd : HasDerivAt (fun t : ℝ => fun i => ((E i ^ t : ℝ) : ℂ))
      (fun i => ((E i ^ s * Real.log (E i) : ℝ) : ℂ)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi : 0 < E i := hσ.eigenvalues_pos i
    simpa only [id_eq,mul_one,one_mul,mul_comm] using
      (HasDerivAt.const_rpow hi (hasDerivAt_id s)).ofReal_comp
  have hr : F (fun i => ((E i ^ s * Real.log (E i) : ℝ) : ℂ)) =
      matrixPower σ s * cfc Real.log σ := by
    apply (basisChange U).injective
    change (basisChange U) ((basisChange U).symm (diagonal (fun i => ((E i ^ s * Real.log (E i) : ℝ) : ℂ)))) = basisChange U _
    rw [StarAlgEquiv.apply_symm_apply,map_mul,matrixPower_basis σ hσ,
      matrixCfc_basis σ hσ.isHermitian,diagonal_mul_diagonal]
    simp only [E,Complex.ofReal_mul]
  simpa only [ContinuousLinearMap.zero_apply,zero_add,hr,hp] using
    (hasDerivAt_const s F).clm_apply hd

theorem matrixPower_continuous (σ : Obs ι) (hσ : σ.PosDef) : Continuous (matrixPower σ) :=
  continuous_iff_continuousAt.mpr fun s => (matrixPower_deriv σ hσ s).continuousAt

theorem matrixPower_log_commute (σ : Obs ι) (hσ : σ.PosDef) (s : ℝ) :
    matrixPower σ s * cfc Real.log σ = cfc Real.log σ * matrixPower σ s := by
  apply (basisChange hσ.isHermitian.eigenvectorUnitary).injective
  change basisChange hσ.isHermitian.eigenvectorUnitary _ = basisChange hσ.isHermitian.eigenvectorUnitary _
  rw [map_mul,map_mul,matrixPower_basis σ hσ,matrixCfc_basis σ hσ.isHermitian,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  exact mul_comm _ _

end StationaryStates.Common
