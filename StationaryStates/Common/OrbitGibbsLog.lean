import StationaryStates.Common.OrbitEntropyRate
import StationaryStates.Common.UcpPower
import StationaryStates.Common.NestedEnergy

/-! B Section 6. The normalization term in the logarithm of the Gibbs
density drops out for every finite generator that kills the identity. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem boxGibbs_log (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    cfc Real.log (boxGibbs β H hH).mat =
      (-β) • H - Real.log (gibbsZ β hH.eigenvalues) • (1 : Obs ι) := by
  let U := hH.eigenvectorUnitary
  let Z := gibbsZ β hH.eigenvalues
  let D := fun i => Real.exp (-β * hH.eigenvalues i) / Z
  have hd : basisChange U (boxGibbs β H hH).mat = diagonal (fun i => (D i : ℂ)) :=
    boxGibbs_basis β H hH
  apply EquivLike.injective (basisChange U)
  rw [matrixCfc_diagonal _ (boxGibbs β H hH).positive.isHermitian Real.log U D hd,
    map_sub,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_smul,map_one,box_diagonal H hH]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul,mul_one,D,Z,Real.log_div (Real.exp_pos _).ne'
        (gibbsZ_pos β hH.eigenvalues).ne',Real.log_exp,Complex.ofReal_sub,Complex.ofReal_mul]
  · simp [Matrix.one_apply_ne h,h]

theorem observableRate_energy (β : ℝ) (H : Obs ι) (hH : H.IsHermitian)
    (L : Obs ι →ₗ[ℂ] Obs ι) (h1 : L 1 = 0) (ρ : Density ι) :
    observableRate L ρ (boxGibbs β H hH) =
      -(ρ.mat * L (cfc Real.log ρ.mat + β • H)).trace.re := by
  rw [observableRate,entropyX,boxGibbs_log,neg_smul,sub_sub_eq_add_sub,
    map_sub,map_add,map_add,map_neg,LinearMap.map_smul_of_tower _ _ (1 : Obs ι),h1]
  simp

variable {d q : ℕ} [NeZero q]

def finiteSiteEntropy (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (Y D : Finset (Fin d → ℤ)) (ρ : Density (Config Y q)) (x : Fin d → ℤ) : ℝ :=
  observableRate (T Y D x) ρ
    (boxGibbs β (boxHamiltonian Y q Φ) (boxHamiltonian_hermitian Y q Φ hΦ))

theorem finiteSiteEntropy_self (T : FiniteSystem d q) (h1 : SystemKillsOne T) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {Y : Finset (Fin d → ℤ)} (ρ : Density (Config Y q)) {x : Fin d → ℤ} (hx : x ∈ Y) :
    finiteSiteEntropy T β Φ hΦ Y Y ρ x = nestedEntropy T β Φ Y ρ x :=
  observableRate_energy β _ _ _ (h1 Y Y (Finset.Subset.refl Y) x hx) ρ

end StationaryStates.Common
