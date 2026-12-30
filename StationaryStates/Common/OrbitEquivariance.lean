import StationaryStates.Common.OrbitRegions
import StationaryStates.Common.ShiftGenerator

/-! Commutation with a bounded operator preserving the local algebra and
intertwining its generator. Apply this to the actual lattice translations. -/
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

include hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay

set_option maxHeartbeats 600000 in
theorem infiniteFlow_equivariant (R : E →L[ℂ] E)
    (hlocal : ∀ n A, ∃ Y B, R (ι n A) = regionToAmbient ι Y B)
    (hcov : ∀ n A, R (latticeGenerator ι T (ι n A)) = latticeGenerator ι T (R (ι n A)))
    {t : ℝ} (ht : 0 ≤ t) (B : E) :
    infiniteFlow ι hiso hcomp ho hg hq t (R B) = R (infiniteFlow ι hiso hcomp ho hg hq t B) := by
  let P := infiniteFlow ι hiso hcomp ho hg hq
  let Q := fun u => (P u).comp R
  have hbQ (u : ℝ) (_hu : 0 ≤ u) : ‖Q u‖ ≤ ‖R‖ :=
    ((P u).opNorm_comp_le R).trans ((mul_le_mul_of_nonneg_right
      (infiniteFlow_opNorm ι hiso hcomp ho hg hq hdense u) (norm_nonneg R)).trans_eq (one_mul _))
  have hcont (x : E) : ContinuousOn (fun u => Q u x) (Set.Ici 0) :=
    infiniteFlow_continuousOn ι hiso hcomp ho hg hq hdense (R x)
  have hgen (n : ℕ) (A : LocalObs (latticeBox d n) q) :
      HasDerivWithinAt (fun u => P u (R (ι n A)))
        (latticeGenerator ι T (R (ι n A))) (Set.Ici 0) 0 := by
    obtain ⟨Y,Z,h⟩ := hlocal n A
    rw [h]
    exact (infiniteFlow_region_generator ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd
      K c hK hct hdecay Y Z).2.2
  have hD (n : ℕ) (A : LocalObs (latticeBox d n) q) (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => Q v (ι n A)) (Q u (latticeGenerator ι T (ι n A)))
        (Set.Ici u) u := by
    change HasDerivWithinAt (fun v => P v (R (ι n A))) (P u (R _)) _ _
    rw [hcov]
    exact orbit_semigroup_deriv P (fun _ _ hs ht =>
      infiniteFlow_add ι hiso hcomp ho hg hq hdense hs ht) _ _ (hgen n A) u hu
  have h := infiniteFlow_compare ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay Q hbQ hcont hD ht
  have hz : Q 0 = R := by
    unfold Q P
    rw [infiniteFlow_zero ι hiso hcomp ho hg hq hdense, ContinuousLinearMap.id_comp]
  rw [hz] at h
  exact DFunLike.congr_fun h B

theorem infiniteFlow_shift (hcov : SystemShift T) (v : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) (B : E) :
    infiniteFlow ι hiso hcomp ho hg hq t (latticeShift ι v B) =
      latticeShift ι v (infiniteFlow ι hiso hcomp ho hg hq t B) := by
  have hm := decay_moment d K c hK hct e he0 hdecay
  refine infiniteFlow_equivariant ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay (latticeShift ι v)
    (fun n A => ⟨_, _, latticeShift_box ι hiso hcomp hdense v n A⟩) ?_ ht B
  intro n A
  rw [← regionToAmbient_box ι hcomp n A]
  exact latticeGenerator_shift ι hiso hcomp hdense T hc hb hl (siteWeight_tendsto d e he0 hm)
    hs h1 he0 hm hd hcov v _ A

theorem infiniteFlow_preserves_translations (hcov : SystemShift T)
    (ν : E →L[ℂ] ℂ) (hν : ∀ v B, ν (latticeShift ι v B) = ν B)
    {t : ℝ} (ht : 0 ≤ t) (v : Fin d → ℤ) (B : E) :
    ν (infiniteFlow ι hiso hcomp ho hg hq t (latticeShift ι v B)) =
      ν (infiniteFlow ι hiso hcomp ho hg hq t B) := by
  rw [infiniteFlow_shift ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay hcov v ht, hν]

end StationaryStates.Common
