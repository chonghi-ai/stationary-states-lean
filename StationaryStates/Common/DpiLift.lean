import StationaryStates.Common.DpiLog
import StationaryStates.Common.DpiChannel

/-! The normalized exterior lift of a density matrix. Its logarithm is
the embedded logarithm plus a scalar multiple of the identity. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {S : Type} [DecidableEq S] {D Y : Finset S} {q : ℕ} [NeZero q]
    (h : D ⊆ Y) (ρ : Density (Config D q))

omit [NeZero q] in
theorem dpi_embed_trace (A : LocalObs D q) :
    (regionEmbed h q A).trace = A.trace * (Fintype.card (Config (Y \ D) q) : ℂ) := by
  change (fromCoords (splitCfg h q) (leftEmbed _ _ A)).trace = _
  rw [trace_fromCoords, trace_leftEmbed]

omit [NeZero q] in
theorem dpi_embed_positive : (regionEmbed h q ρ.mat).PosSemidef := by
  have he := posSemidef_conjTranspose_mul_self (regionEmbed h q (CFC.sqrt ρ.mat))
  rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul,
    Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg ρ.mat).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg] at he
  exact he

def dpiLift : Density (Config Y q) where
  mat := (Fintype.card (Config (Y \ D) q) : ℝ)⁻¹ • regionEmbed h q ρ.mat
  positive := by
    exact (dpi_embed_positive h ρ).smul (by positivity)
  normalized := by
    rw [← Complex.coe_smul, Matrix.trace_smul, dpi_embed_trace h, ρ.normalized,
      one_mul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (by positivity)]

theorem dpiLift_posDef (hρ : ρ.mat.PosDef) : (dpiLift h ρ).mat.PosDef := by
  have hp := (dpi_embed_positive h ρ)
  exact (hp.posDef_iff_isUnit.mpr (hρ.isUnit.map (regionEmbed h q))).smul (by positivity)

theorem dpiLift_log (hρ : ρ.mat.PosDef) :
    cfc Real.log (dpiLift h ρ).mat =
      Real.log (Fintype.card (Config (Y \ D) q) : ℝ)⁻¹ • (1 : LocalObs Y q) +
        regionEmbed h q (cfc Real.log ρ.mat) :=
  cfcLog_embed_smul (regionEmbed h q) _ hρ _ (by positivity)

theorem dpiLift_restrict : restrictState h (dpiLift h ρ) = ρ := by
  apply Density.eq_of_mat
  apply eq_of_trace_tests
  intro A
  rw [restrictState_pairing]
  dsimp only [dpiLift]
  rw [smul_mul_assoc, ← map_mul, ← Complex.coe_smul, Matrix.trace_smul, dpi_embed_trace h,
    smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm,
    inv_mul_cancel₀ (by positivity), mul_one]

end StationaryStates.Common
