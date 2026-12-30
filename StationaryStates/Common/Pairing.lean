import StationaryStates.Common.Boxes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Matrix.Order

/-!
Finite-volume conventions shared by A, §3 and B, §§3, 8.
We use ordinary trace and the positive square root from functional calculus.
There is no assumption of detailed balance on an unspecified generator.
-/

noncomputable section

namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-- Singular density matrices are allowed. Faithfulness, when needed, is PosDef. -/
structure Density (ι : Type) [Fintype ι] where
  mat : Obs ι
  positive : mat.PosSemidef
  normalized : mat.trace = 1

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Density.tensor (ρ : Density ι) (σ : Density κ) : Density (ι × κ) where
  mat := ρ.mat ⊗ₖ σ.mat
  positive := ρ.positive.kronecker σ.positive
  normalized := by rw [trace_kronecker, ρ.normalized, σ.normalized, one_mul]

variable [DecidableEq ι] [DecidableEq κ]

theorem Density.tensor_restrict (ρ : Density ι) (σ : Density κ) (A : Obs ι) (B : Obs κ) :
    ((ρ.tensor σ).mat * leftEmbed ι κ A).trace = (ρ.mat * A).trace ∧
    ((ρ.tensor σ).mat * rightEmbed ι κ B).trace = (σ.mat * B).trace :=
  ⟨product_restrict_left ι κ ρ.mat σ.mat σ.normalized A,
    product_restrict_right ι κ ρ.mat σ.mat ρ.normalized B⟩

/-- The normalized trace state for any nonempty finite basis, including Fin 2. -/
def mixed (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Density ι where
  mat := (Fintype.card ι : ℝ)⁻¹ • (1 : Obs ι)
  positive := (Matrix.PosDef.one.smul (inv_pos.mpr
    (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : (0 : ℝ) < _))).posSemidef
  normalized := by
    rw [trace_smul, trace_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem mixed_faithful [Nonempty ι] : (mixed ι).mat.PosDef :=
  Matrix.PosDef.one.smul (inv_pos.mpr
    (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : (0 : ℝ) < _))

/-- The actual finite-dimensional KMS pairing of the manuscripts. -/
def kmsForm (γ : Density ι) (X Y : Obs ι) : ℂ :=
  (Xᴴ * (CFC.sqrt γ.mat * Y * CFC.sqrt γ.mat)).trace

theorem kmsForm_one_left (γ : Density ι) (Y : Obs ι) :
    kmsForm γ 1 Y = (γ.mat * Y).trace := by
  unfold kmsForm
  rw [conjTranspose_one, Matrix.one_mul, trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self γ.mat γ.positive.nonneg]

theorem kmsForm_conj (γ : Density ι) (X Y : Obs ι) :
    star (kmsForm γ X Y) = kmsForm γ Y X := by
  have hs := (CFC.sqrt_nonneg γ.mat).posSemidef.isHermitian.eq
  unfold kmsForm
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_mul, conjTranspose_mul, hs, Matrix.mul_assoc, trace_mul_comm (CFC.sqrt γ.mat)]
  simp only [Matrix.mul_assoc]

/-- Algebraic predual with no star on the tested observable. -/
def IsTraceDual (L P : Obs ι →ₗ[ℂ] Obs ι) : Prop :=
  ∀ σ X, (P σ * X).trace = (σ * L X).trace

/-- Weighted adjoint convention, first slot conjugate linear. -/
def IsKMSAdjoint (γ : Density ι) (L D : Obs ι →ₗ[ℂ] Obs ι) : Prop :=
  ∀ X Y, kmsForm γ X (L Y) = kmsForm γ (D X) Y

/-- Heisenberg transition for one Kraus operator, without a unitality assumption. -/
def transition (V : Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  (LinearMap.mulRight ℂ V).comp (LinearMap.mulLeft ℂ Vᴴ)

/-- Schrödinger transition for the same operator. -/
def preTransition (V : Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  (LinearMap.mulRight ℂ Vᴴ).comp (LinearMap.mulLeft ℂ V)

theorem transition_dual (V : Obs ι) :
    IsTraceDual (transition V) (preTransition V) := by
  intro σ X
  change ((V * σ * Vᴴ) * X).trace = (σ * (Vᴴ * X * V)).trace
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm V]
  simp only [Matrix.mul_assoc]

/-- Finite type test for a single balanced transition. The coefficient relation
must be proved separately for the actual Gaussian kernels. -/
theorem transition_kms (γ : Density ι) (V : Obs ι)
    (h : V * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Vᴴ) :
    IsKMSAdjoint γ (transition V) (transition V) := by
  intro X Y
  let S := CFC.sqrt γ.mat
  have hS : V * S = S * Vᴴ := h
  change (Xᴴ * (S * (Vᴴ * Y * V) * S)).trace = ((Vᴴ * X * V)ᴴ * (S * Y * S)).trace
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    _ = (Xᴴ * ((V * S) * Y * (S * Vᴴ))).trace := by
      rw [hS]
      simp only [Matrix.mul_assoc, hS]
    _ = (Vᴴ * (Xᴴ * V) * (S * Y * S)).trace := by
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm Vᴴ]
      simp only [Matrix.mul_assoc]

section CP

open scoped Matrix.Norms.L2Operator CStarAlgebra

/-- Bundle mathlib's operator norm and C⋆ identity only in this scope. -/
local instance matrixCStar (n : Type) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Obs n) where

/-- Amplification is positive for the concrete extension by an identity. -/
theorem leftEmbed_cp {r : Type} [Fintype r] (M : CStarMatrix r r (Obs ι)) (h : 0 ≤ M) :
    0 ≤ M.map (leftEmbed ι κ) :=
  (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (leftEmbed ι κ)).map_cstarMatrix_nonneg M h

end CP

end StationaryStates.Common
