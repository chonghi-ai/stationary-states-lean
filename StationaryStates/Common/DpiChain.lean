import StationaryStates.Common.DpiLift

/-! Conditional entropy and the chain rule for a normalized exterior
lift. The normalization constant disappears in a difference. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {S : Type} [DecidableEq S] {D Y : Finset S} {q : ℕ} [NeZero q]
    (h : D ⊆ Y) (ρ : Density (Config D q))

def dpiEntropy {ι : Type} [Fintype ι] [DecidableEq ι] (τ : Density ι) :=
  -(τ.mat * cfc Real.log τ.mat).trace.re

theorem dpiLift_entropy (σ : Density (Config Y q)) (hm : restrictState h σ = ρ)
    (hρ : ρ.mat.PosDef) :
    dpiEntropy σ - dpiEntropy ρ =
      Real.log (Fintype.card (Config (Y \ D) q) : ℝ) - relativeEntropy σ (dpiLift h ρ) := by
  have hpair := restrictState_pairing h σ (cfc Real.log ρ.mat)
  rw [hm] at hpair
  rw [dpiEntropy, dpiEntropy, relativeEntropy, entropyX, dpiLift_log h ρ hρ, Matrix.mul_sub,
    Matrix.mul_add, mul_smul_comm, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    ← hpair, Matrix.trace_smul, σ.normalized, Complex.real_smul, mul_one,
    Complex.sub_re, Complex.add_re, Complex.ofReal_re, Real.log_inv]
  ring

theorem dpiLift_chain (ρ' : Density (Config D q)) (σ' : Density (Config Y q))
    (hm' : restrictState h σ' = ρ') (hρ : ρ.mat.PosDef) (hρ' : ρ'.mat.PosDef) :
    relativeEntropy σ' (dpiLift h ρ) - relativeEntropy σ' (dpiLift h ρ') =
      relativeEntropy ρ' ρ := by
  have hpair := restrictState_pairing h σ' (entropyX ρ'.mat ρ.mat)
  rw [hm'] at hpair
  rw [relativeEntropy, relativeEntropy, relativeEntropy, hpair, ← Complex.sub_re,
    ← Matrix.trace_sub, ← Matrix.mul_sub]
  simp only [entropyX, dpiLift_log h ρ hρ, dpiLift_log h ρ' hρ', map_sub]
  congr 3
  abel

theorem dpiLift_log_test (L : LocalObs Y q →ₗ[ℂ] LocalObs Y q) (h1 : L 1 = 0)
    (σ : Density (Config Y q)) (hρ : ρ.mat.PosDef) :
    L (entropyX σ.mat (dpiLift h ρ).mat) =
      L (cfc Real.log σ.mat - regionEmbed h q (cfc Real.log ρ.mat)) := by
  rw [entropyX, dpiLift_log h ρ hρ, map_sub, map_add, L.map_smul_of_tower,
    h1, smul_zero, zero_add, map_sub]

end StationaryStates.Common
