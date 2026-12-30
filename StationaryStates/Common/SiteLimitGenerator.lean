import StationaryStates.Common.SiteLimitModels
import StationaryStates.Common.SiteLimitConvergence

/-! Convergence to the absolutely summable site generator for both translated samplers. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

def quasiGeneratorLimit (T : FiniteSystem d q) : Prop :=
  let I := quasiInclusion d q
  ∀ (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q),
    let B := regionToAmbient I Y A
    Summable (fun x => ‖siteLimit I T x B‖) ∧
      HasSum (fun x => siteLimit I T x B) (latticeGenerator I T B) ∧
      Tendsto (fun n => ambientGenerator I T n B) atTop (𝓝 (latticeGenerator I T B))

include hd in
theorem quasiGeneratorLimit_of_system (T : FiniteSystem d q) (hs : SystemSupport T)
    (h1 : SystemKillsOne T) (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    {e : ℕ → ℝ} (hl : SystemLocality T e) (h0 : ∀ j, 0 ≤ e j)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j)) :
    quasiGeneratorLimit T := by
  unfold quasiGeneratorLimit
  intro I Y A B
  obtain ⟨r,hr'⟩ := ambient_cover Y
  unfold B
  rw [regionToAmbient_eq I quasiInclusion_comp hr']
  have hm := decay_moment d K c hK hct e h0 hdecay
  have he := siteWeight_tendsto d e h0 hm
  have ht := latticeGenerator_abs I quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    T hc hb hl he hs h1 h0 hm hd r (regionEmbed hr' q A)
  exact ⟨ht, ht.of_norm.hasSum,
    ambientGenerator_tendsto I quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      T hc hb hl hs h1 h0 hd K c hK hct hdecay r _⟩

include hβ hd hq hR hr htr hf hθ in
theorem translated_generator_convergence :
    quasiGeneratorLimit (lindbladSystem q β κ hκ Φ hΦ F) ∧
      quasiGeneratorLimit (clockSystem q β κ hκ Φ hΦ F θ) := by
  obtain ⟨e,K,c,hK,hc,_,h0,hdec,_,hL,hC⟩ :=
    translated_finiteRange_locality β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  obtain ⟨ls,l1,lc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨cs,c1,cc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  exact ⟨quasiGeneratorLimit_of_system hd _ ls l1 lc lb hL h0 K c hK hc hdec,
    quasiGeneratorLimit_of_system hd _ cs c1 cc cb hC h0 K c hK hc hdec⟩

end StationaryStates.Common
