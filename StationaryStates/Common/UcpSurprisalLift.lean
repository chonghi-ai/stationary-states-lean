import StationaryStates.Common.UcpSurprisalRegion
import StationaryStates.Common.OrbitPreFaithful

/-! The trivial second factor and the two consequences of B Lemma 5.1
for observables lifted to a larger state. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem lemmaB51_trivial {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : Density ι) (hσ : σ.mat.PosDef) :
    let d := (Fintype.card ι : ℝ)
    let s := Real.log d • (1 : Obs ι) - cfc Real.log σ.mat
    s.PosSemidef ∧ (σ.mat * s^2).trace.re ≤ surprisalConstant d := by
  intro d s
  have hd : 1 ≤ d := by
    have hh : 1 ≤ Fintype.card ι := Fintype.card_pos
    unfold d
    exact_mod_cast hh
  have hle : σ.mat ≤ d • (1 : Obs ι) :=
    (density_le_one σ).trans (by simpa only [one_smul] using
      smul_le_smul_of_nonneg_right hd (zero_le_one : (0 : Obs ι) ≤ 1))
  have he : s = entropyX (d • (1 : Obs ι)) σ.mat := by
    rw [entropyX,← Algebra.algebraMap_eq_smul_one,cfc_algebraMap,Algebra.algebraMap_eq_smul_one]
  have hm := surprisal_moment σ _ hσ hle
  have ht : (d • (1 : Obs ι)).trace.re = d^2 := by
    rw [trace_smul,trace_one,Complex.real_smul,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      Complex.ofReal_re,sq]
  rw [ht] at hm
  rw [he]
  exact ⟨surprisal_nonneg hσ hle,hm⟩

variable {S : Type} [DecidableEq S] {X Y Z : Finset S} {q : ℕ}

theorem lift_posSemidef (g : Y ⊆ Z) (A : LocalObs Y q) (ha : A.PosSemidef) :
    (regionEmbed g q A).PosSemidef := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [hB,map_mul,StarHomClass.map_star,Matrix.star_eq_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

theorem lift_hsNorm_sq (g : Y ⊆ Z) (ρ : Density (Config Z q))
    (A : LocalObs Y q) (ha : A.IsHermitian) :
    hsNorm (regionEmbed g q A * CFC.sqrt ρ.mat)^2 = ((restrictState g ρ).mat * A^2).trace.re := by
  rw [hsNorm_density_sq ρ _ (regionEmbed_hermitian g q A ha),← map_pow,restrictState_pairing]

theorem conditionalSurprisal_lift (h : X ⊆ Y) (g : Y ⊆ Z)
    (ρ : Density (Config Z q)) (hσ : (restrictState g ρ).mat.PosDef) :
    let A := regionEmbed g q (conditionalSurprisal h (restrictState g ρ))
    A.PosSemidef ∧ hsNorm (A * CFC.sqrt ρ.mat)^2 ≤
      surprisalConstant (Fintype.card (Config (Y \ X) q) : ℝ) := by
  obtain ⟨ha,he⟩ := conditionalSurprisal_bound h _ hσ
  exact ⟨lift_posSemidef g _ ha,(lift_hsNorm_sq g ρ _ ha.isHermitian).trans_le he⟩

theorem conditionalSurprisal_update (h : X ⊆ Y) (g : Y ⊆ Z)
    (σ : Density (Config Y q)) (T : LocalObs Z q) (ht : partialTrace (h.trans g) q T = 0) :
    (T * regionEmbed g q (conditionalSurprisal h σ)).trace =
      -(T * regionEmbed g q (cfc Real.log σ.mat)).trace := by
  rw [conditionalSurprisal_expand,map_sub,regionEmbed_trans,mul_sub,trace_sub,
    ← partialTrace_pairing,ht,zero_mul,trace_zero,zero_sub]

end StationaryStates.Common
