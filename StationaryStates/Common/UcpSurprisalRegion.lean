import StationaryStates.Common.UcpSurprisalTensor
import StationaryStates.Common.DpiLog

/-! B Lemma 5.1 in the actual coordinates of nested regions. X is the
untouched part, so its complement in Y carries the dimension constant. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {S : Type} [DecidableEq S] {X Y Z : Finset S} {q : ℕ}
  (h : X ⊆ Y) (σ : Density (Config Y q))

def conditionalSurprisal (h : X ⊆ Y) (σ : Density (Config Y q)) : LocalObs Y q :=
  entropyX ((Fintype.card (Config (Y \ X) q) : ℝ) •
    regionEmbed h q (restrictState h σ).mat) σ.mat

theorem surprisal_partialTrace_le :
    σ.mat ≤ (Fintype.card (Config (Y \ X) q) : ℝ) • regionEmbed h q (restrictState h σ).mat :=
  blockTrace_coords_le (splitCfg h q) σ.mat σ.positive

theorem surprisal_comparison_trace :
    (((Fintype.card (Config (Y \ X) q) : ℝ) • regionEmbed h q (restrictState h σ).mat).trace).re =
      (Fintype.card (Config (Y \ X) q) : ℝ)^2 := by
  let e := splitCfg h q
  change (((Fintype.card (Config (Y \ X) q) : ℝ) • fromCoords e
    (leftEmbed (Config X q) (Config (Y \ X) q) (restrictState h σ).mat)).trace).re = _
  rw [trace_smul,trace_fromCoords,trace_leftEmbed,(restrictState h σ).normalized,one_mul,
    Complex.real_smul,Complex.ofReal_natCast,← sq,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,Complex.ofReal_re]

theorem conditionalSurprisal_bound (hσ : σ.mat.PosDef) :
    (conditionalSurprisal h σ).PosSemidef ∧
      (σ.mat * conditionalSurprisal h σ ^ 2).trace.re ≤
        surprisalConstant (Fintype.card (Config (Y \ X) q) : ℝ) := by
  have hle := surprisal_partialTrace_le h σ
  have hm := surprisal_moment σ _ hσ hle
  rw [surprisal_comparison_trace] at hm
  exact ⟨surprisal_nonneg hσ hle,hm⟩

theorem conditionalSurprisal_expand :
    conditionalSurprisal h σ =
      regionEmbed h q (cfc Real.log ((Fintype.card (Config (Y \ X) q) : ℝ) •
        (restrictState h σ).mat)) - cfc Real.log σ.mat := by
  have hh : ((Fintype.card (Config (Y \ X) q) : ℝ) • (restrictState h σ).mat).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,(restrictState h σ).positive.isHermitian.eq]
  rw [conditionalSurprisal,entropyX,← cfcLog_embed (regionEmbed h q) _ hh,
    ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem conditionalSurprisal_empty (σ : Density (Config Y q)) :
    conditionalSurprisal (Finset.empty_subset Y) σ =
      Real.log (Fintype.card (Config Y q) : ℝ) • (1 : LocalObs Y q) - cfc Real.log σ.mat := by
  rw [conditionalSurprisal,entropyX,restrictState_empty,map_one,Finset.sdiff_empty,
    ← Algebra.algebraMap_eq_smul_one,cfc_algebraMap,Algebra.algebraMap_eq_smul_one]

end StationaryStates.Common
