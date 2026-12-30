import StationaryStates.Common.UcpDlrLaw

/-! The matrix-unit form of the cylinder DLR ratios. The entire
imaginary-time factor appears precisely on configurations agreeing
outside the tested support. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
variable {β J : ℝ} {p : DlrLaw} {X Y : Finset (Fin 2 → ℤ)}

def dlrDiagonal (p : DlrLaw) (Y : Finset (Fin 2 → ℤ)) : LocalObs Y 2 :=
  diagonal (fun σ => (p Y σ : ℂ))

def DlrMatrixRatios (β J : ℝ) (p : DlrLaw) : Prop :=
  ∀ (X Y : Finset (Fin 2 → ℤ)) (h : DlrCover 1 X Y) (B : LocalObs X 2),
    let C := regionEmbed h.subset 2 B
    dlrOrbit (isingEnergy J Y) C ((β:ℂ)*Complex.I) * dlrDiagonal p Y = dlrDiagonal p Y * C

theorem IsingDLR.matrixRatios (hp : IsingDLR β J p) : DlrMatrixRatios β J p := by
  intro X Y h B C
  ext σ τ : 2
  dsimp only [C,dlrDiagonal]
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,dlrOrbit_imaginary,regionEmbed_apply]
  by_cases hs : AgreeOff X σ τ
  · rw [if_pos hs,hp X Y h σ τ hs,Complex.ofReal_mul,mul_right_comm]
  · rw [if_neg hs,mul_zero,mul_zero,zero_mul]

theorem DlrMatrixRatios.toDLR (hp : DlrMatrixRatios β J p) : IsingDLR β J p := by
  intro X Y h σ τ hs
  let a := restrictCfg h.subset σ
  let b := restrictCfg h.subset τ
  have hm := congrArg (fun A : LocalObs Y 2 => A σ τ)
    (hp X Y h (Matrix.single a b 1))
  dsimp only [dlrDiagonal,a,b] at hm
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,dlrOrbit_imaginary,regionEmbed_apply,
    if_pos hs,Matrix.single_apply_same,mul_one,mul_one,← Complex.ofReal_mul] at hm
  exact Complex.ofReal_injective hm.symm

theorem dlr_ratios_iff : IsingDLR β J p ↔ DlrMatrixRatios β J p :=
  ⟨IsingDLR.matrixRatios,DlrMatrixRatios.toDLR⟩

end StationaryStates.Common
