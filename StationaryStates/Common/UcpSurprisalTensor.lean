import StationaryStates.Common.UcpSurprisalBlocks
import StationaryStates.Common.UcpSurprisalBound

/-! B Lemma 5.1 on an arbitrary finite tensor product with the traced-out
factor first. The comparison matrix is fixed by the actual marginal. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def secondMarginal (σ : Density (ι × κ)) : Obs κ :=
  ∑ a : ι, σ.mat.submatrix (fun j => (a,j)) (fun k => (a,k))

theorem secondMarginal_trace (σ : Density (ι × κ)) :
    (secondMarginal σ).trace = 1 := by
  let e := Equiv.prodComm ι κ
  change (blockTrace ((fromCoords e).symm σ.mat)).trace = 1
  rw [blockTrace_trace,← trace_fromCoords e,StarAlgEquiv.apply_symm_apply,σ.normalized]

theorem secondMarginal_le (σ : Density (ι × κ)) :
    σ.mat ≤ (Fintype.card ι : ℝ) • rightEmbed ι κ (secondMarginal σ) := by
  let e := Equiv.prodComm ι κ
  have he : fromCoords e (leftEmbed κ ι (blockTrace ((fromCoords e).symm σ.mat))) =
      rightEmbed ι κ (secondMarginal σ) := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 2
    exact mul_comm ((secondMarginal σ) i j) ((1 : Obs ι) a b)
  rw [← he]
  exact blockTrace_coords_le e σ.mat σ.positive

theorem secondMarginal_pairing (σ : Density (ι × κ)) (B : Obs κ) :
    (secondMarginal σ * B).trace = (σ.mat * rightEmbed ι κ B).trace := by
  let e := Equiv.prodComm ι κ
  have he : fromCoords e (leftEmbed κ ι B) = rightEmbed ι κ B := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 2
    exact mul_comm (B i j) ((1 : Obs ι) a b)
  change (blockTrace ((fromCoords e).symm σ.mat) * B).trace = _
  rw [blockTrace,trace_blocks_pair,← trace_fromCoords e,map_mul,
    StarAlgEquiv.apply_symm_apply,he]

def surprisalConstant (d : ℝ) : ℝ :=
  Real.log (d^2 + Real.exp 1)^2 + 4 / Real.exp 1^2

theorem lemmaB51 (σ : Density (ι × κ)) (hσ : σ.mat.PosDef) :
    let d := (Fintype.card ι : ℝ)
    let s := entropyX (d • rightEmbed ι κ (secondMarginal σ)) σ.mat
    s.PosSemidef ∧ (σ.mat * s^2).trace.re ≤ surprisalConstant d := by
  intro d s
  have hp := secondMarginal_le σ
  refine ⟨surprisal_nonneg hσ hp,?_⟩
  have h := surprisal_moment σ _ hσ hp
  rw [trace_smul,trace_rightEmbed,secondMarginal_trace,mul_one,
    Complex.real_smul,Complex.ofReal_natCast,← sq,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,Complex.ofReal_re] at h
  exact h

end StationaryStates.Common
