import StationaryStates.Common.L2Near

/-! Both site families use their own support Hamiltonians before taking the total flow. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [DecidableEq Ω] {X Y : Finset Ω} {h : X ⊆ Y} {q : ℕ}
variable (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (x : ι → Ω) (hx : ∀ i, x i ∈ D i)
variable (β κ : ℝ) (hκ : 0 < κ)
variable (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
variable {α : ι → Type} [∀ i, Fintype (α i)] (F : (i : ι) → α i → LocalObs {x i} q)
variable {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q} (hQ : BoxSupported h Q) (h1 : Q 1 = 0)

include hQ h1

theorem near_step_siteGen (s : ℝ) (hs : 0 ≤ s) (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let T := fun i => outerSiteGen (hD i) (hx i) q β κ hκ Φ hΦ (F i)
    let U := ∑ i ∈ I, T i
    let V := ∑ i ∈ I with Disjoint X (D i), T i
    (∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t V R‖ ≤ ‖R‖) →
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ *
      ∑ i ∈ I with ¬ Disjoint X (D i), ∫ u in (0 : ℝ)..s, ‖T i (opExp u U A)‖ := by
  intro A T U V hV
  have hT : ∀ i ∈ I, BoxSupported (hD i) (T i) :=
    fun i _ => (outerSiteGen_supported (hD i) (hx i) q β κ hκ Φ hΦ (F i)).1
  exact near_step_bound I D hD T hT hQ h1 s hs B hV

theorem near_step_siteClock (θ s : ℝ) (hs : 0 ≤ s) (B : LocalObs (Y \ X) q) :
    let A := regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q B
    let T := fun i => outerSiteClock (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ
    let U := ∑ i ∈ I, T i
    let V := ∑ i ∈ I with Disjoint X (D i), T i
    (∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t V R‖ ≤ ‖R‖) →
    ‖Q (opExp s U A)‖ ≤ ‖Q.toContinuousLinearMap‖ *
      ∑ i ∈ I with ¬ Disjoint X (D i), ∫ u in (0 : ℝ)..s, ‖T i (opExp u U A)‖ := by
  intro A T U V hV
  have hT : ∀ i ∈ I, BoxSupported (hD i) (T i) :=
    fun i _ => (outerSiteClock_supported (hD i) (hx i) q β κ hκ Φ hΦ (F i) θ).1
  exact near_step_bound I D hD T hT hQ h1 s hs B hV

end StationaryStates.Common
