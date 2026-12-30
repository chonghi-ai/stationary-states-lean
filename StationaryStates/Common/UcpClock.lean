import StationaryStates.Common.UcpRegion
import StationaryStates.Common.SiteLimitNet

/-! Clock differences are the exponential of the single-site Lindblad
generator minus the identity, first at finite support and then in the limit. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E]

theorem ambientExp_tendsto {I : Type} {l : Filter I} {F : I → E →L[ℂ] E} {L : E →L[ℂ] E}
    (h : Tendsto F l (𝓝 L)) (t : ℝ) :
    Tendsto (fun i => ambientExp (F i) t) l (𝓝 (ambientExp L t)) := by
  have he := (NormedSpace.exp_analytic (𝕂 := ℝ) (t • L)).continuousAt
  exact he.tendsto.comp (h.const_smul t)

variable {d q : ℕ}
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (hq : 1 ≤ q) {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (s₀ : ℝ) (hs : SiteSquareBound F s₀)
    (θ : ℝ) (hθ : 0 ≤ θ)

include hiso hcomp hdense hq hs hθ

theorem quasiSite_clock_eq {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D) :
    quasiSite ι (clockSystem q β κ hκ Φ hΦ F θ) D x =
      ambientExp (quasiSite ι (lindbladSystem q β κ hκ Φ hΦ F) D x) θ -
        ContinuousLinearMap.id ℂ E := by
  apply denseBoxes_ext_above ι hcomp hdense D
  intro n hD A
  have hL := quasiSite_apply ι hiso hcomp hdense _
    (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2
    (lindbladSystem_bound q hq β κ hκ Φ hΦ F s₀ hs) hx hD
  have hC := quasiSite_apply ι hiso hcomp hdense _
    (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
    (clockSystem_bound_two q β κ hκ Φ hΦ F θ hθ) hx hD
  rw [hC, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ambientExp_intertwine _ (ι n) _ hL A θ, clockSystem_valid _ _ _ _ _ _ _ _ hD hx,
    lindbladSystem_valid _ _ _ _ _ _ _ hD hx, outerSiteClock,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub]

theorem siteLimit_clock_eq (x : Fin d → ℤ)
    (h : Tendsto (fun D => quasiSite ι (lindbladSystem q β κ hκ Φ hΦ F) D x)
      atTop (𝓝 (siteLimit ι (lindbladSystem q β κ hκ Φ hΦ F) x))) :
    siteLimit ι (clockSystem q β κ hκ Φ hΦ F θ) x =
      ambientExp (siteLimit ι (lindbladSystem q β κ hκ Φ hΦ F) x) θ -
        ContinuousLinearMap.id ℂ E := by
  have hl := (ambientExp_tendsto h θ).sub (tendsto_const_nhds (x := ContinuousLinearMap.id ℂ E))
  apply Tendsto.limUnder_eq
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact (quasiSite_clock_eq ι hiso hcomp hdense hq β κ hκ Φ hΦ F s₀ hs θ hθ
    (show x ∈ D from hD (Finset.mem_singleton_self _))).symm

end StationaryStates.Common
