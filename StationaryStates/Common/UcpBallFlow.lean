import StationaryStates.Common.UcpPropagationQuasi
import StationaryStates.Common.UcpRegion

/-! The auxiliary flow of A v5 L921 and B v4 L1541. Each summand uses its
own ball. The flow is UCP and preserves every local algebra containing all
the balls, including the comparison box. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hg : ∀ Y D x, GKForm (T Y D x)) (hs : SystemSupport T)
    (I : Finset (Fin d → ℤ)) (m : ℕ)

def quasiBallFlow (s : ℝ) : QuasiLocal d q →L[ℂ] QuasiLocal d q :=
  ambientExp (∑ i : ↥I, quasiSite (quasiInclusion d q) T (ballSupport I m i) i.val) s

include hc hb

theorem quasiBallFlow_apply (n : ℕ) (h : ∀ i, ballSupport I m i ⊆ latticeBox d n)
    (s : ℝ) (A : LocalObs (latticeBox d n) q) :
    quasiBallFlow T I m s (quasiInclusion d q n A) =
      quasiInclusion d q n (opExp s
        (∑ i : ↥I, T (latticeBox d n) (ballSupport I m i) i.val) A) :=
  ambient_intertwine_sum (quasiInclusion d q n)
    (fun i : ↥I => quasiSite (quasiInclusion d q) T (ballSupport I m i) i.val)
    (fun i => T (latticeBox d n) (ballSupport I m i) i.val)
    (fun i => quasiSite_apply (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      T hc hb (center_in_ball m i.val) (h i)) Finset.univ s A

theorem quasiBallFlow_box (N : ℕ) (h : m ≤ N) (s : ℝ) {A : QuasiLocal d q}
    (hA : A ∈ Set.range (quasiInclusion d q N)) :
    quasiBallFlow T (latticeBox d (N-m)) m s A ∈ Set.range (quasiInclusion d q N) := by
  obtain ⟨B,rfl⟩ := hA
  exact ⟨_,(quasiBallFlow_apply T hc hb _ m N
    (boundary_inner N m h (Finset.Subset.refl _)) s B).symm⟩

include hg in
theorem quasiBallFlow_ucp {s : ℝ} (ht : 0 ≤ s) :
    let P := quasiBallFlow T I m s
    P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 := by
  intro P
  let D := Finset.univ.biUnion (ballSupport I m)
  let L := fun n => ∑ i : ↥I, T (latticeBox d n) (ballSupport I m i) i.val
  have hL (n : ℕ) : GKForm (L n) := gkForm_sum Finset.univ _ (fun _ _ => hg _ _ _)
  refine boxAction_ucp (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) D P (fun n => opExp s (L n)) ?_
    (fun n _ => gkForm_cp (hL n) ht) (fun n _ => gkForm_unital (hL n) s)
  intro n hn
  exact quasiBallFlow_apply T hc hb I m n (fun i _ hi =>
    hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)) s

include hg hs in
theorem quasiSite_ball_profile (i : ↥I) :
    let L := quasiSite (quasiInclusion d q) T (ballSupport I m i) i.val
    AmbientSupported (quasiInclusion d q) (ballSupport I m i) L ∧
      AmbientUCPGenerator L ∧ ‖L‖ ≤ M := by
  intro L
  have hx : i.val ∈ ballSupport I m i := center_in_ball m i.val
  refine ⟨quasiSite_supported (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hb hs hx, ?_,
    quasiSite_bound (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      T hc hb hx⟩
  intro t ht
  have h := quasiSite_flow_ucp (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hb hg hx ht
  exact ⟨h.1,h.2.1⟩

end StationaryStates.Common
