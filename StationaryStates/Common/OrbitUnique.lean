import StationaryStates.Common.OrbitComparison

/-! Uniqueness from equality on the local algebra, without an assumed core
or invariance of that algebra under either infinite-volume semigroup. -/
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

theorem orbit_semigroup_deriv (Q : ℝ → E →L[ℂ] E)
    (hadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Q (t+s) = (Q t).comp (Q s))
    (x y : E) (hx : HasDerivWithinAt (fun v => Q v x) y (Set.Ici 0) 0)
    (u : ℝ) (hu : 0 ≤ u) :
    HasDerivWithinAt (fun v => Q v x) (Q u y) (Set.Ici u) u := by
  have h₁ : HasDerivWithinAt (fun v => Q v x) y (Set.Ici 0) (u-u) := by
    rw [sub_self]
    exact hx
  have h₂ : HasDerivWithinAt (fun v => Q (v-u) x) y (Set.Ici u) u := by
    have hs := h₁.scomp u (h := fun v => v-u) (((hasDerivAt_id u).sub_const u).hasDerivWithinAt
      (s := Set.Ici u)) (fun v hv => show 0 ≤ v-u from sub_nonneg.mpr hv)
    simpa only [Function.comp_def, one_smul] using hs
  have h₃ : HasDerivWithinAt (fun v => Q u (Q (v-u) x)) (Q u y) (Set.Ici u) u :=
    ((Q u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt u h₂
  have h (v : ℝ) (hv : u ≤ v) : Q v x = Q u (Q (v-u) x) := by
    have hs := hadd u (v-u) hu (sub_nonneg.mpr hv)
    rw [add_sub_cancel] at hs
    exact DFunLike.congr_fun hs x
  exact h₃.congr (fun v hv => h v hv) (h u le_rfl)

include hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay

theorem infiniteFlow_unique (Q : ℝ → E →L[ℂ] E)
    (hz : Q 0 = ContinuousLinearMap.id ℂ E)
    (hadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Q (t+s) = (Q t).comp (Q s))
    (hQ : ∀ t : ℝ, 0 ≤ t → ‖Q t‖ ≤ 1)
    (hcont : ∀ x : E, ContinuousOn (fun t => Q t x) (Set.Ici 0))
    (hgen : ∀ r A, HasDerivWithinAt (fun u => Q u (ι r A))
      (latticeGenerator ι T (ι r A)) (Set.Ici 0) 0) :
    ∀ t : ℝ, 0 ≤ t → Q t = infiniteFlow ι hiso hcomp ho hg hq t := by
  intro t ht
  have h := infiniteFlow_compare ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay Q hQ hcont
    (fun r A => orbit_semigroup_deriv Q hadd _ _ (hgen r A)) ht
  rwa [hz, ContinuousLinearMap.id_comp] at h

end StationaryStates.Common
