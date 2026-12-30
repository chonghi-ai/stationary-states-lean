import StationaryStates.Batch52

/-! Compact-time volume control for a system. All comparisons are in a single
finite algebra, without any input from infinite-volume dynamics. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def OrbitCauchy {d q : ℕ} (T : FiniteSystem d q) : Prop :=
  ∀ {r : ℕ} (A : LocalObs (latticeBox d r) q) (t₀ : ℝ), 0 ≤ t₀ →
    ∀ ε : ℝ, 0 < ε →
      ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
      ∀ t ∈ Set.Icc 0 t₀,
      ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
        interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε

variable {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (β κ s₀ : ℝ) (hβ : 0 < β)
    (R : ℕ) (hR : 1 ≤ R) (S : ℝ)
    {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hrange : InteractionRange Φ R) (ht : SiteStrength Φ S)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hs : SiteSquareBound F s₀)

include hd hq hβ hR hrange ht hs

theorem lindblad_orbit_cauchy : OrbitCauchy (lindbladSystem q β κ hκ Φ hΦ F) :=
  fun {r} => lindblad_finiteRange_uniform_cauchy d q r hd hq β κ s₀ hβ R hR S
    hκ Φ hΦ hrange ht F hs

theorem clock_orbit_cauchy (θ : ℝ) (hθ : 0 ≤ θ) :
    OrbitCauchy (clockSystem q β κ hκ Φ hΦ F θ) :=
  fun {r} => clock_finiteRange_uniform_cauchy d q r hd hq β κ s₀ hβ R hR S θ hθ
    hκ Φ hΦ hrange ht F hs

end StationaryStates.Common
