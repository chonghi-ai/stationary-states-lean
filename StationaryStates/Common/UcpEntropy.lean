import StationaryStates.Batch52

/-! Matrix powers, modular translates, and the interpolation integrand in A §5. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixPower (σ : Obs ι) (s : ℝ) : Obs ι := cfc (fun x : ℝ => x ^ s) σ

def entropyX (σ γ : Obs ι) : Obs ι := cfc Real.log σ - cfc Real.log γ

/-- The modular time is measured in units of iβ. -/
def thermalConj (γ : Obs ι) (s : ℝ) (V : Obs ι) : Obs ι :=
  matrixPower γ s * V * matrixPower γ (-s)

def weightedDefect (σ γ : Obs ι) (s : ℝ) (V : Obs ι) : Obs ι :=
  matrixPower σ ((1+2*s)/4) *
    (thermalConj γ (-(s/2)) V * entropyX σ γ - entropyX σ γ * thermalConj γ (-(s/2)) V) *
    matrixPower σ ((1-2*s)/4)

def hsSquared (V : Obs ι) : ℝ := (Vᴴ * V).trace.re

theorem matrixCfc_basis (σ : Obs ι) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    basisChange hσ.eigenvectorUnitary (cfc f σ) =
      diagonal (fun i => (f (hσ.eigenvalues i) : ℂ)) := by
  rw [hσ.cfc_eq]
  exact (basisChange hσ.eigenvectorUnitary).apply_symm_apply _

theorem matrixPower_basis (σ : Obs ι) (hσ : σ.PosDef) (s : ℝ) :
    basisChange hσ.isHermitian.eigenvectorUnitary (matrixPower σ s) =
      diagonal (fun i => ((hσ.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) :=
  matrixCfc_basis σ hσ.isHermitian _

theorem matrixPower_add (σ : Obs ι) (hσ : σ.PosDef) (s t : ℝ) :
    matrixPower σ (s+t) = matrixPower σ s * matrixPower σ t := by
  apply (basisChange hσ.isHermitian.eigenvectorUnitary).injective
  change basisChange hσ.isHermitian.eigenvectorUnitary _ = basisChange hσ.isHermitian.eigenvectorUnitary _
  rw [map_mul,matrixPower_basis σ hσ,matrixPower_basis σ hσ,matrixPower_basis σ hσ,
    diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  rw [Real.rpow_add (hσ.eigenvalues_pos i),Complex.ofReal_mul]

theorem matrixPower_zero (σ : Obs ι) (hσ : σ.PosDef) : matrixPower σ 0 = 1 := by
  apply (basisChange hσ.isHermitian.eigenvectorUnitary).injective
  change basisChange hσ.isHermitian.eigenvectorUnitary _ = basisChange hσ.isHermitian.eigenvectorUnitary _
  rw [map_one,matrixPower_basis σ hσ]
  simp

theorem matrixPower_one (σ : Obs ι) (hσ : σ.PosDef) : matrixPower σ 1 = σ := by
  apply (basisChange hσ.isHermitian.eigenvectorUnitary).injective
  change basisChange hσ.isHermitian.eigenvectorUnitary _ = basisChange hσ.isHermitian.eigenvectorUnitary _
  rw [matrixPower_basis σ hσ, box_diagonal σ hσ.isHermitian]
  simp

theorem matrixPower_hermitian (σ : Obs ι) (s : ℝ) : (matrixPower σ s).IsHermitian :=
  cfc_predicate (fun x : ℝ => x ^ s) σ

theorem matrixPower_half (σ : Obs ι) (hσ : σ.PosDef) : matrixPower σ (1/2) = CFC.sqrt σ := by
  have hn : 0 ≤ matrixPower σ (1/2) := by
    have h := posSemidef_conjTranspose_mul_self (matrixPower σ (1/4))
    rw [(matrixPower_hermitian _ _).eq,← matrixPower_add σ hσ,
      show (1:ℝ)/4+1/4=1/2 by norm_num] at h
    exact h.nonneg
  symm
  apply (CFC.sqrt_eq_iff _ _ hσ.posSemidef.nonneg hn).mpr
  rw [← matrixPower_add σ hσ, show (1:ℝ)/2+1/2=1 by norm_num, matrixPower_one σ hσ]

end StationaryStates.Common
