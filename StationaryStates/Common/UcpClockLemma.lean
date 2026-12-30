import StationaryStates.Common.UcpClockForms

/-! B v4 Lemma 8.6 in the original Gibbs pairing, for the box
Hamiltonian of the given interaction and all the translated inputs. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem kmsForm_neg_real {ι : Type} [Fintype ι] [DecidableEq ι] (γ : Density ι)
    (L : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι) (h : kmsForm γ A (L A) ≤ 0) :
    kmsForm γ A (-L A) = (kmsDirichlet γ L A : ℂ) := by
  have he : kmsForm γ A (-L A) = -kmsForm γ A (L A) := by
    simp only [kmsForm, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
  rw [he, kmsDirichlet, Complex.ofReal_neg, Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (Complex.nonpos_iff.mp h).2)]

theorem lemma86 {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Λ : Finset (Fin d → ℤ)) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hF : ∀ x i, (F x i).IsHermitian)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ) (A : LocalObs Λ q) :
    let H := boxHamiltonian Λ q Φ
    let hH := boxHamiltonian_hermitian Λ q Φ hΦ
    let γ := boxGibbs β H hH
    let M := (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ (∑ i, ‖F 0 i‖^2)
    let a := (1 - Real.exp (-θ * M)) / M
    let L := lindbladSum (Finset.Subset.refl Λ) q β κ hκ H hH (fun x => F x.val)
    let G := clockSum (Finset.Subset.refl Λ) q β κ hκ H hH (fun x => F x.val) θ
    0 ≤ (a : ℂ) * kmsForm γ A (-L A) ∧ (a : ℂ) * kmsForm γ A (-L A) ≤ kmsForm γ A (-G A) := by
  intro H hH γ M a L G
  let h := Finset.Subset.refl Λ
  let S := fun x : ↥Λ => F x.val
  have hS := fun x : ↥Λ => hF x.val
  have ht := clockSum_comparison h q β κ hκ H hH S hS _ hf.squareBound.nonneg
    (fun x => hf.squareBound x.val) θ hθ A
  rw [kmsForm_neg_real γ L A (lindbladSum_kms_nonpos h q β κ hκ H hH S hS A),
    kmsForm_neg_real γ G A (clockSum_kms_nonpos h q β κ hκ H hH S θ hS hθ A),
    ← Complex.ofReal_mul]
  exact ⟨Complex.nonneg_iff.mpr ⟨ht.1,rfl⟩, Complex.le_def.mpr ⟨ht.2,rfl⟩⟩

end StationaryStates.Common
