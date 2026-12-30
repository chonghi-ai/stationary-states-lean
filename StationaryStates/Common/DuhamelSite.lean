import StationaryStates.Common.NearDuhamel

/-! Both site families use their own support Hamiltonians before taking the total flow. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {Ω ι : Type} [DecidableEq Ω] {X Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (x : ι → Ω) (hx : ∀ i, x i ∈ D i)
variable (β κ : ℝ) (hκ : 0 < κ)
variable (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
variable {α : ι → Type} [∀ i, Fintype (α i)] (F : (i : ι) → α i → LocalObs {x i} q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q} (hQ : BoxSupported h Q) (h1 : Q 1 = 0)

include hQ h1

theorem duhamel_siteGen (s : ℝ) (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let T := fun i => outerSiteGen (hD i) (hx i) q β κ hκ Φ hΦ (F i)
    let U := ∑ i ∈ I, T i
    let V := ∑ i ∈ I with Disjoint X (D i), T i
    Q (opExp s U A) = ∑ i ∈ I with ¬ Disjoint X (D i),
      ∫ u in (0 : ℝ)..s, opExp (s - u) V (Q (T i (opExp u U A))) := by
  intro A T U V
  have hs : ∀ i ∈ I, BoxSupported (hD i) (T i) :=
    fun i _ => (outerSiteGen_supported (hD i) (hx i) q β κ hκ Φ hΦ (F i)).1
  exact duhamel_near I D hD T hs hQ h1 s B

theorem duhamel_siteClock (θ s : ℝ) (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let T := fun i => outerSiteClock (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ
    let U := ∑ i ∈ I, T i
    let V := ∑ i ∈ I with Disjoint X (D i), T i
    Q (opExp s U A) = ∑ i ∈ I with ¬ Disjoint X (D i),
      ∫ u in (0 : ℝ)..s, opExp (s - u) V (Q (T i (opExp u U A))) := by
  intro A T U V
  have hs : ∀ i ∈ I, BoxSupported (hD i) (T i) :=
    fun i _ => (outerSiteClock_supported (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ).1
  exact duhamel_near I D hD T hs hQ h1 s B

end StationaryStates.Common
