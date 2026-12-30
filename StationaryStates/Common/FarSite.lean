import StationaryStates.Common.FarSum
import StationaryStates.Common.OuterSite

/-! Vary the supporting region, the site and the jump index type across the finite family. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω ι : Type} [DecidableEq Ω] {X Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (x : ι → Ω) (hx : ∀ i, x i ∈ D i)
variable (β κ : ℝ) (hκ : 0 < κ)
variable (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
variable {α : ι → Type} [∀ i, Fintype (α i)] (F : (i : ι) → α i → LocalObs {x i} q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q} (hQ : BoxSupported h Q)

include hQ

theorem farSiteGen (s : ℝ) :
    let L' := ∑ i ∈ I with Disjoint X (D i),
      outerSiteGen (hD i) (hx i) q β κ hκ Φ hΦ (F i)
    (∀ R, Q (L' R) = L' (Q R)) ∧
    (∀ R, Q (opExp s L' R) = opExp s L' (Q R)) ∧
    (Q 1 = 0 → ∀ A : LocalObs (Y \ X) q,
      Q (opExp s L' (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q A)) = 0) := by
  let T := fun i => outerSiteGen (hD i) (hx i) q β κ hκ Φ hΦ (F i)
  have hs : ∀ i ∈ I, BoxSupported (hD i) (T i) :=
    fun i _ => (outerSiteGen_supported (hD i) (hx i) q β κ hκ Φ hΦ (F i)).1
  exact ⟨fun R => DFunLike.congr_fun (farSum_commute I D hD T hs hQ) R,
    fun R => DFunLike.congr_fun (farSum_exp_commute I D hD T hs hQ s) R,
    fun h1 => farSum_exp_kill I D hD T hs hQ h1 s⟩

theorem farSiteClock (θ s : ℝ) :
    let L' := ∑ i ∈ I with Disjoint X (D i),
      outerSiteClock (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ
    (∀ R, Q (L' R) = L' (Q R)) ∧
    (∀ R, Q (opExp s L' R) = opExp s L' (Q R)) ∧
    (Q 1 = 0 → ∀ A : LocalObs (Y \ X) q,
      Q (opExp s L' (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q A)) = 0) := by
  let T := fun i => outerSiteClock (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ
  have hs : ∀ i ∈ I, BoxSupported (hD i) (T i) :=
    fun i _ => (outerSiteClock_supported (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ).1
  exact ⟨fun R => DFunLike.congr_fun (farSum_commute I D hD T hs hQ) R,
    fun R => DFunLike.congr_fun (farSum_exp_commute I D hD T hs hQ s) R,
    fun h1 => farSum_exp_kill I D hD T hs hQ h1 s⟩

end StationaryStates.Common
