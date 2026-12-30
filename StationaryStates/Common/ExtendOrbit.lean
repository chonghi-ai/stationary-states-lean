import StationaryStates.Common.ExtendBound

/-! Uniform bounds transfer continuity and convergence from boxes to the full algebra. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator Topology
open Filter

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

include hdense in
theorem denseBoxes_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ n A, dist (ι n A) x < ε := by
  obtain ⟨y, hy, hmem⟩ := Metric.dense_iff.mp hdense x ε hε
  obtain ⟨n, A, rfl⟩ := Set.mem_iUnion.mp hmem
  exact ⟨n, A, hy⟩

theorem boxContract_dist (P : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) (x y : E) :
    dist (P x) (P y) ≤ dist x y := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  simpa only [one_mul] using P.le_of_opNorm_le hP (x-y)

theorem boxContract_pair (P Q : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (x y : E) :
    dist (P x) (Q x) ≤ dist y x + dist (P y) (Q y) + dist y x := by
  apply (dist_triangle (P x) (P y) (Q x)).trans
  have h1 : dist (P x) (P y) ≤ dist y x := (boxContract_dist P hP x y).trans_eq (dist_comm x y)
  have h2 := (dist_triangle (P y) (Q y) (Q x)).trans
    (add_le_add (le_refl _) (boxContract_dist Q hQ y x))
  rw [add_assoc]
  exact add_le_add h1 h2

include hdense in
theorem denseBoxes_strongContinuousOn {T : Type} [TopologicalSpace T]
    (P : T → E →L[ℂ] F) (s : Set T) (hbound : ∀ t ∈ s, ‖P t‖ ≤ 1)
    (hcont : ∀ n A, ContinuousOn (fun t => P t (ι n A)) s) (x : E) :
    ContinuousOn (fun t => P t x) s := by
  apply Metric.continuousOn_iff'.mpr
  intro t ht ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨n,A,hA⟩ := denseBoxes_approx ι hdense x hthird
  have hn := Metric.continuousOn_iff'.mp (hcont n A) t ht _ hthird
  filter_upwards [hn, self_mem_nhdsWithin] with u hu hus
  exact (boxContract_pair (P u) (P t) (hbound u hus) (hbound t ht) x (ι n A)).trans_lt
    (by linarith only [hu,hA])

include hdense in
theorem denseBoxes_uniformLimit {T : Type} {I : Type} {l : Filter I}
    (P : T → E →L[ℂ] F) (Q : I → T → E →L[ℂ] F) (s : Set T)
    (hP : ∀ t ∈ s, ‖P t‖ ≤ 1)
    (hQ : ∀ᶠ i in l, ∀ t ∈ s, ‖Q i t‖ ≤ 1)
    (hconv : ∀ n A, TendstoUniformlyOn (fun i t => Q i t (ι n A)) (fun t => P t (ι n A)) l s)
    (x : E) : TendstoUniformlyOn (fun i t => Q i t x) (fun t => P t x) l s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨n,A,hA⟩ := denseBoxes_approx ι hdense x hthird
  have hn := Metric.tendstoUniformlyOn_iff.mp (hconv n A) _ hthird
  filter_upwards [hn,hQ] with i hi hQi
  intro t ht
  exact (boxContract_pair (P t) (Q i t) (hP t ht) (hQi t ht) x (ι n A)).trans_lt
    (by linarith only [hi t ht,hA])

end StationaryStates.Common
