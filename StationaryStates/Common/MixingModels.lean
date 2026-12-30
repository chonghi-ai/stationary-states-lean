import StationaryStates.Common.MixingTimes

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

def lindbladBoxes : BoxPredual d q :=
  fun N => lindbladPreSum (Finset.Subset.refl (latticeBox d N)) q β κ hκ
    (boxHamiltonian (latticeBox d N) q Φ) (boxHamiltonian_hermitian (latticeBox d N) q Φ hΦ)
    (fun x => F x.val)

def clockBoxes : BoxPredual d q :=
  fun N => clockPreSum (Finset.Subset.refl (latticeBox d N)) q β κ hκ
    (boxHamiltonian (latticeBox d N) q Φ) (boxHamiltonian_hermitian (latticeBox d N) q Φ hΦ)
    (fun x => F x.val) θ

theorem lindblad_fullBox (D : Finset (Fin d → ℤ)) :
    (∑ x ∈ D, (lindbladSystem q β κ hκ Φ hΦ F) D D x) =
      lindbladSum (Finset.Subset.refl D) q β κ hκ (boxHamiltonian D q Φ)
        (boxHamiltonian_hermitian D q Φ hΦ) (fun x => F x.val) := by
  rw [Finset.sum_subtype D (fun x => (Iff.rfl : x ∈ D ↔ x ∈ D)),lindbladSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lindbladSystem_valid q β κ hκ Φ hΦ F (Finset.Subset.refl D) x.property]
  simp only [outerSiteGen,regionEmbed_self]
  rfl

theorem clock_fullBox (D : Finset (Fin d → ℤ)) :
    (∑ x ∈ D, (clockSystem q β κ hκ Φ hΦ F θ) D D x) =
      clockSum (Finset.Subset.refl D) q β κ hκ (boxHamiltonian D q Φ)
        (boxHamiltonian_hermitian D q Φ hΦ) (fun x => F x.val) θ := by
  rw [Finset.sum_subtype D (fun x => (Iff.rfl : x ∈ D ↔ x ∈ D)),clockSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [clockSystem_valid q β κ hκ Φ hΦ F θ (Finset.Subset.refl D) x.property]
  simp only [outerSiteClock,outerSiteGen,regionEmbed_self,clockDiff,clockUpdate]
  rfl

theorem lindbladBoxes_dual :
    BoxTraceDual (lindbladSystem q β κ hκ Φ hΦ F) (lindbladBoxes β κ hκ Φ hΦ F) := by
  intro N
  rw [lindblad_fullBox]
  exact lindbladSum_dual _ _ _ _ _ _ _ _

theorem clockBoxes_dual :
    BoxTraceDual (clockSystem q β κ hκ Φ hΦ F θ) (clockBoxes β κ hκ Φ hΦ F θ) := by
  intro N
  rw [clock_fullBox]
  exact clockSum_dual _ _ _ _ _ _ _ _ _

end StationaryStates.Common
