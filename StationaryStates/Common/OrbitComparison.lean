import StationaryStates.Common.OrbitStability
import StationaryStates.Common.OrbitInterpolation
import StationaryStates.Common.UcpUniform

/-! A bounded weak solution with the derivative prescribed on the local
algebra is determined by its initial map. This does not assume that the
infinite trajectory stays in the local algebra. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (ho : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x))
    {r n : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

variable
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] (Q : ℝ → E →L[ℂ] F)
    {C : ℝ} (hB : ∀ t : ℝ, 0 ≤ t → ‖Q t‖ ≤ C)
    (hC : ∀ x : E, ContinuousOn (fun t => Q t x) (Set.Ici 0))
    (hD : ∀ r A (u : ℝ), 0 ≤ u → HasDerivWithinAt (fun v => Q v (ι r A))
      (Q u (latticeGenerator ι T (ι r A))) (Set.Ici u) u)

include hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay hB hC hD

theorem orbit_comparison_eventually (A : LocalObs (latticeBox d r) q)
    {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : t ≤ t₀) :
    ∀ᶠ H : ℕ in atTop, ‖Q t (ι r A) - Q 0 (ambientFlow ι T H t (ι r A))‖ ≤
      C * (bulkDelta d M t₀ e H * ‖A‖) * t := by
  filter_upwards [orbit_bulk_eventually ι hiso hcomp hdense T hc hb hl hs h1 he0 hg hq hd hM
    K c hK hct hdecay A t₀] with H hH
  refine orbit_comparison_bound Q hB hC (ambientGenerator ι T H) _ (latticeGenerator ι T) _
    t ht ?_ (fun u hu => hH.2 u ⟨hu.1, hu.2.trans ht₀⟩)
  intro u hu
  change HasDerivWithinAt (fun v => Q v (ambientFlow ι T H (t-u) (ι r A)))
    (Q u (latticeGenerator ι T (ambientFlow ι T H (t-u) (ι r A)))) (Set.Ici u) u
  rw [ambientFlow_trajectory ι hiso hcomp hdense T hc hb hH.1]
  exact hD H _ u hu.1

theorem infiniteFlow_compare_local (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    Q t (ι r A) = Q 0 (infiniteFlow ι hiso hcomp ho hg hq t (ι r A)) := by
  let t₀ := max 1 t
  have hd' := orbit_delta_tendsto d hd M t₀ hM (le_max_left _ _) K c hK hct e he0 hdecay
  have h0 : Tendsto (fun H => C * (bulkDelta d M t₀ e H * ‖A‖) * t) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hd'.mul_const ‖A‖).const_mul C).mul_const t
  have hQ := ((Q 0).continuous.tendsto _).comp
    (ambientFlow_tendsto ι hiso hcomp hdense hc hb ho hg hq (ι r A) ht)
  have hlim := ((tendsto_const_nhds (x := Q t (ι r A))).sub hQ).norm
  apply sub_eq_zero.mp
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hlim h0
    (orbit_comparison_eventually ι hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM
      K c hK hct hdecay Q hB hC hD A ht (le_max_right _ _)))

theorem infiniteFlow_compare {t : ℝ} (ht : 0 ≤ t) :
    Q t = (Q 0).comp (infiniteFlow ι hiso hcomp ho hg hq t) :=
  denseBoxes_ext ι hdense _ _ fun _ A =>
    infiniteFlow_compare_local ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
      K c hK hct hdecay Q hB hC hD A ht

end StationaryStates.Common
