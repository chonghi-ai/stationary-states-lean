import StationaryStates.Common.OrbitPreFaithful
import StationaryStates.Common.UcpSurprisalOrder

/-! A finite-dimensional reference for A Lemma 7.3. Raising the smallest
eigenvalue to at least 1/d while keeping the largest at most one costs
at most a factor two in trace. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ρ : Density ι)

def balanceRef (ρ : Density ι) : Obs ι :=
  (1 - (Fintype.card ι : ℝ)⁻¹) • ρ.mat + (Fintype.card ι : ℝ)⁻¹ • (1 : Obs ι)

theorem balanceRef_window :
    ρ.mat ≤ balanceRef ρ ∧
    (Fintype.card ι : ℝ)⁻¹ • (1 : Obs ι) ≤ balanceRef ρ ∧ balanceRef ρ ≤ 1 := by
  let r := (Fintype.card ι : ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ 1-r := sub_nonneg.mpr (inv_le_one_of_one_le₀
    (by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card ι)))
  have hm := density_le_one ρ
  refine ⟨?_,le_add_of_nonneg_left (smul_nonneg hs ρ.positive.nonneg),?_⟩
  · calc
      _ = (1-r) • ρ.mat + r • ρ.mat := by rw [← add_smul,sub_add_cancel,one_smul]
      _ ≤ _ := add_le_add le_rfl (smul_le_smul_of_nonneg_left hm hr)
  · calc
      _ ≤ (1-r) • (1 : Obs ι) + r • (1 : Obs ι) :=
        add_le_add (smul_le_smul_of_nonneg_left hm hs) le_rfl
      _ = 1 := by rw [← add_smul,sub_add_cancel,one_smul]

theorem balanceRef_posDef : (balanceRef ρ).PosDef :=
  posDef_of_matrix_le (PosDef.one.smul (by positivity : 0 < (Fintype.card ι : ℝ)⁻¹))
    (balanceRef_window ρ).2.1

theorem balanceRef_normalize :
    ∃ (τ : Density ι) (Z : ℝ), 0 < Z ∧ Z ≤ 2 ∧ τ.mat.PosDef ∧ τ.mat = Z⁻¹ • balanceRef ρ := by
  let r := (Fintype.card ι : ℝ)⁻¹
  let Z := 2 - r
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card ι))
  have hZ : 0 < Z := by unfold Z; linarith
  have ht : (balanceRef ρ).trace = (Z : ℂ) := by
    rw [balanceRef,trace_add,trace_smul,trace_smul,ρ.normalized,trace_one,
      Complex.real_smul,Complex.real_smul,mul_one,← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),← Complex.ofReal_add]
    congr 1
    unfold Z r
    ring
  have hp := (balanceRef_posDef ρ).smul (inv_pos.mpr hZ)
  have hn : (Z⁻¹ • balanceRef ρ).trace = 1 := by
    rw [trace_smul,ht,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by positivity)]
  exact ⟨⟨_,hp.posSemidef,hn⟩,Z,hZ,sub_le_self _ hr,hp,rfl⟩

end StationaryStates.Common
