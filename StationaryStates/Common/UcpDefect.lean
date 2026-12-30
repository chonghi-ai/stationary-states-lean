import StationaryStates.Common.UcpEntropy

/-! Algebraic identities for the modular commutator and the Hilbert–Schmidt square. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem thermalConj_add (γ : Obs ι) (hγ : γ.PosDef) (s t : ℝ) (V : Obs ι) :
    thermalConj γ (s+t) V = thermalConj γ s (thermalConj γ t V) := by
  simp only [thermalConj,neg_add_rev,matrixPower_add γ hγ,mul_assoc]

theorem thermalConj_zero (γ : Obs ι) (hγ : γ.PosDef) (V : Obs ι) :
    thermalConj γ 0 V = V := by
  simp [thermalConj,matrixPower_zero γ hγ]

theorem thermalConj_commutator (σ γ : Obs ι) (hγ : γ.PosDef) (V : Obs ι) :
    let N := matrixPower γ (-(1/2)) * σ * matrixPower γ (-(1/2))
    CFC.sqrt γ * (V * N - N * V) * CFC.sqrt γ =
      thermalConj γ (1/2) V * σ - σ * thermalConj γ (-(1/2)) V := by
  dsimp only
  have hr : matrixPower γ (-(1/2)) * matrixPower γ (1/2) = 1 := by
    rw [← matrixPower_add γ hγ,neg_add_cancel,matrixPower_zero γ hγ]
  have hl : matrixPower γ (1/2) * matrixPower γ (-(1/2)) = 1 := by
    rw [← matrixPower_add γ hγ,add_neg_cancel,matrixPower_zero γ hγ]
  simp only [← matrixPower_half γ hγ,thermalConj,neg_neg,mul_sub,sub_mul,mul_assoc,hr,mul_one]
  rw [← mul_assoc (matrixPower γ (1/2)) (matrixPower γ (-(1/2))), hl,one_mul]

theorem weightedDefect_sq (σ γ : Obs ι) (hσ : σ.PosDef) (s : ℝ) (V : Obs ι) :
    let W := thermalConj γ (-(s/2)) V * entropyX σ γ -
      entropyX σ γ * thermalConj γ (-(s/2)) V
    hsSquared (weightedDefect σ γ s V) =
      (Wᴴ * (matrixPower σ (1/2+s) * W * matrixPower σ (1/2-s))).trace.re := by
  have h (A B W : Obs ι) (ha : A.IsHermitian) (hb : B.IsHermitian) :
      hsSquared (A * W * B) = (Wᴴ * (A * A * W * (B * B))).trace.re := by
    rw [hsSquared,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,
      mul_assoc B,Matrix.trace_mul_comm B]
    simp only [mul_assoc]
  rw [weightedDefect,h _ _ _ (matrixPower_hermitian _ _) (matrixPower_hermitian _ _),
    ← matrixPower_add σ hσ, ← matrixPower_add σ hσ,
    show (1+2*s)/4 + (1+2*s)/4 = 1/2+s by ring,
    show (1-2*s)/4 + (1-2*s)/4 = 1/2-s by ring]

end StationaryStates.Common
