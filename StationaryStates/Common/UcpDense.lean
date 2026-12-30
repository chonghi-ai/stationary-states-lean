import StationaryStates.Common.UcpInterior

/-! Approximate a whole matrix of entries using one common box. This makes it
possible to approximate positive elements by local Gram matrices. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))

include hcomp in
theorem common_box_matrix {r : Type} [Fintype r] (B : CStarMatrix r r E)
    (hB : ∀ i j, B i j ∈ ⋃ n, Set.range (ι n)) :
    ∃ (m : ℕ) (A : r → r → LocalObs (latticeBox d m) q),
      B = CStarMatrix.ofMatrix (Matrix.of fun i j => ι m (A i j)) := by
  have h : ∀ i j, ∃ n, ∃ A, ι n A = B i j := fun i j => Set.mem_iUnion.mp (hB i j)
  choose n X he using h
  let m := Finset.univ.sup fun p : r × r => n p.1 p.2
  have hm (i j : r) : n i j ≤ m :=
    Finset.le_sup (f := fun p : r × r => n p.1 p.2) (Finset.mem_univ (i,j))
  refine ⟨m, fun i j => regionEmbed (latticeBox_mono (hm i j)) q (X i j), ?_⟩
  exact CStarMatrix.ext fun i j => ((hcomp (hm i j) (X i j)).trans (he i j)).symm

include hcomp hdense in
theorem common_box_matrix_approx {r : Type} [Fintype r] (B : CStarMatrix r r E) :
    ∃ (m : ℕ → ℕ) (A : ∀ n, r → r → LocalObs (latticeBox d (m n)) q),
      Tendsto (fun n => CStarMatrix.ofMatrix (Matrix.of fun i j => ι (m n) (A n i j)))
        atTop (𝓝 B) := by
  have h : ∀ i j, ∃ u : ℕ → E, (∀ n, u n ∈ ⋃ m, Set.range (ι m)) ∧
      Tendsto u atTop (𝓝 (B i j)) :=
    fun i j => mem_closure_iff_seq_limit.mp (hdense (B i j))
  choose u hu hv using h
  let U := fun n => CStarMatrix.ofMatrix (Matrix.of fun i j => u i j n)
  have ht : Tendsto U atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hv i j
  choose m A he using fun n => common_box_matrix ι hcomp (U n) (fun i j => hu i j n)
  exact ⟨m, A, ht.congr' (Eventually.of_forall he)⟩

theorem cstar_entry_tendsto {r : Type} {A : ℕ → CStarMatrix r r E} {B : CStarMatrix r r E}
    (h : Tendsto A atTop (𝓝 B)) (i j : r) :
    Tendsto (fun n => A n i j) atTop (𝓝 (B i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j

theorem cstar_map_tendsto {r : Type} {A : ℕ → CStarMatrix r r E} {B : CStarMatrix r r E}
    (h : Tendsto A atTop (𝓝 B)) (F : E →L[ℂ] E) :
    Tendsto (fun n => (A n).map F) atTop (𝓝 (B.map F)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (F.continuous.tendsto _).comp (cstar_entry_tendsto h i j)

end StationaryStates.Common
