import StationaryStates.Common.LocalityRestriction
import StationaryStates.Common.ScaleModels
import StationaryStates.Common.TailMoment

/-! B 8.2. Keep the user's locality bound in both error terms.
The exponential majorant used in the limiting argument belongs to
a separate profile supplied by finite range, not to the given weight. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {M : ℝ} {e f : ℕ → ℝ}

omit [NeZero q] in
theorem SystemLocality.min_weight (h : SystemLocality T e) (k : SystemLocality T f) :
    SystemLocality T (fun i => min (e i) (f i)) :=
  fun Y D W hw hy x hx i hi hz => le_min
    (h Y D W hw hy x hx i hi hz) (k Y D W hw hy x hx i hi hz)

theorem comparison_weight_mono (d N m r : ℕ) (M t : ℝ)
    (hf : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ e j)
    (he : Summable (shellTailTerm d N m e)) :
    comparisonD1 d N m r M t f + shellD2 d N m f ≤
      comparisonD1 d N m r M t e + shellD2 d N m e := by
  have hle (j) : shellTailTerm d N m f j ≤ shellTailTerm d N m e j := by
    unfold shellTailTerm
    split
    · exact mul_le_mul_of_nonneg_left (h j) (by positivity)
    · exact le_rfl
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left (add_le_add (h m) (le_refl _))
      (by positivity)
  · exact (Summable.of_nonneg_of_le (shellTailTerm_nonneg d N m f hf) hle he).tsum_le_tsum hle he

def GivenWeightComparison (T : FiniteSystem d q) (M : ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ P, QuasiDynamics T P → ∀ r N m : ℕ, 1 ≤ m → ∀ hN : r+2*m ≤ N,
    Summable (shellTailTerm d N m e) ∧
    ∀ A : LocalObs (latticeBox d r) q, ∀ t : ℝ, 0 ≤ t →
      ‖P t (quasiInclusion d q r A) -
        quasiInclusion d q N (fullTrajectory T A N (by omega) t)‖ ≤
      t * ‖A‖ * (comparisonD1 d N m r M t e + shellD2 d N m e)

theorem quasiFlow_given_weight (hc : SystemCompatible T) (hb : SystemBound T M)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (hg : ∀ Y D x, GKForm (T Y D x))
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hM : 2 ≤ M)
    (hm : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hw : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0))
    (hl : quasiSiteLocality T e)
    (hf : SystemLocality T f) (hfm : Antitone f) (hf0 : ∀ j, 0 ≤ f j)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, f j ≤ K * (1+(j:ℝ))^d * Real.exp (-c*j)) :
    GivenWeightComparison T M e := by
  intro P hp r N m hmi hN
  have hsum := shellTailTerm_summable d N m e he hw
  let w := fun j => min (e j) (f j)
  have hw0 : ∀ j, 0 ≤ w j := fun j => le_min (he j) (hf0 j)
  have hwm : Antitone w := fun _ _ h => min_le_min (hm h) (hfm h)
  have hwl : SystemLocality T w := (hl.restrict hc hb).min_weight hf
  refine ⟨hsum,?_⟩
  intro A t ht
  have hh := quasiFlow_comparison hc hb hwl hs h1 hg hd hq hM hwm hw0 K c hK hct
    (fun j => (min_le_right _ _).trans (hdecay j)) hp hmi hN A ht
  exact hh.trans (mul_le_mul_of_nonneg_left
    (comparison_weight_mono d N m r M t hw0 (fun _ => min_le_left _ _) hsum)
    (mul_nonneg ht (norm_nonneg _)))

variable {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

include hβ hd hq hR hr htr hf hθ in
theorem lemmaB82_given (hm : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hw : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0)) :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    let L := lindbladSystem q β κ hκ Φ hΦ F
    let C := clockSystem q β κ hκ Φ hΦ F θ
    (quasiSiteLocality L e → GivenWeightComparison L M e) ∧
    (quasiSiteLocality C e → GivenWeightComparison C M e) := by
  intro M L C
  obtain ⟨f,K,c,hK,hc,hfm,hf0,hdec,_,hl,hwc⟩ :=
    translated_finiteRange_locality β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  obtain ⟨ls,l1,lc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨cs,c1,cc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  have hM : 2 ≤ M := samplerBound_ge_two _ _ _
  exact ⟨fun h => quasiFlow_given_weight lc lb ls l1 (lindbladSystem_gk q β κ hκ Φ hΦ F)
      hd hq hM hm he hw h hl hfm hf0 K c hK hc hdec,
    fun h => quasiFlow_given_weight cc cb cs c1 (clockSystem_gk q β κ hκ Φ hΦ F θ hθ)
      hd hq hM hm he hw h hwc hfm hf0 K c hK hc hdec⟩

end StationaryStates.Common
