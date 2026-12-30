import StationaryStates.Batch22

/-! Finite overlap indices and the purely set-theoretic depth condition. -/
namespace StationaryStates.Common

variable {Ω ι : Type} [DecidableEq Ω]
variable (I : Finset ι) (D : ι → Finset Ω)

def nearIndices (Z : Finset Ω) : Finset ι := I.filter fun i => ¬ Disjoint Z (D i)

theorem mem_nearIndices (Z : Finset Ω) (i : ι) :
    i ∈ nearIndices I D Z ↔ i ∈ I ∧ ¬ Disjoint Z (D i) :=
  Finset.mem_filter

def Safe (R : Finset Ω) : ℕ → Finset Ω → Prop
  | 0, _ => True
  | j+1, Z => Disjoint Z R ∧ ∀ i ∈ nearIndices I D Z, Safe R j (D i)

variable (R Z : Finset Ω)

theorem safe_zero : Safe I D R 0 Z := by
  rw [Safe]
  trivial

theorem safe_succ_iff (j : ℕ) :
    Safe I D R (j+1) Z ↔ Disjoint Z R ∧ ∀ i ∈ nearIndices I D Z, Safe I D R j (D i) := by
  rw [Safe]

theorem safe_one_iff : Safe I D R 1 Z ↔ Disjoint Z R := by
  rw [safe_succ_iff]
  exact ⟨And.left, fun hd => ⟨hd, fun i _ => safe_zero I D R (D i)⟩⟩

theorem safe_two_iff :
    Safe I D R 2 Z ↔ Disjoint Z R ∧ ∀ i ∈ nearIndices I D Z, Disjoint (D i) R := by
  rw [safe_succ_iff]
  simp only [safe_one_iff]

theorem safe_empty (hd : Disjoint Z R) (he : nearIndices I D Z = ∅) (k : ℕ) :
    Safe I D R k Z := by
  cases k with
  | zero => exact safe_zero I D R Z
  | succ j =>
    rw [safe_succ_iff, he]
    exact ⟨hd, fun i hi => (Finset.notMem_empty i hi).elim⟩

end StationaryStates.Common
