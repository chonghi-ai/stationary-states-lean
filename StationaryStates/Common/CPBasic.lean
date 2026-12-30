import StationaryStates.Batch40

/-! Positivity of all finite block amplifications, in the concrete matrix order. -/
noncomputable section
namespace StationaryStates.Common

open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology Matrix.Norms.L2Operator

/-- Flatten a matrix of blocks in the order (amplification index, system index). -/
def cpBlock {r ι : Type} (A : r → r → Obs ι) : Obs (r × ι) :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

/-- Complete positivity imposes no unitality condition. -/
def IsCP {ι : Type} [Fintype ι] (L : Obs ι →ₗ[ℂ] Obs ι) : Prop :=
  ∀ (r : Type) [Fintype r] (A : r → r → Obs ι), (cpBlock A).PosSemidef →
    (cpBlock (fun i j => L (A i j))).PosSemidef

variable {ι : Type} [Fintype ι] {L M : Obs ι →ₗ[ℂ] Obs ι}

theorem isCP_id (ι : Type) [Fintype ι] : IsCP (LinearMap.id : Obs ι →ₗ[ℂ] Obs ι) :=
  fun _ _ _ h => h

theorem isCP_zero (ι : Type) [Fintype ι] : IsCP (0 : Obs ι →ₗ[ℂ] Obs ι) :=
  fun _ _ _ _ => Matrix.PosSemidef.zero

theorem IsCP.add (hL : IsCP L) (hM : IsCP M) : IsCP (L + M) :=
  fun r _ A h => (hL r A h).add (hM r A h)

theorem IsCP.smul (hL : IsCP L) {t : ℝ} (ht : 0 ≤ t) : IsCP (t • L) :=
  fun r _ A h => (hL r A h).smul ht

theorem IsCP.comp (hL : IsCP L) (hM : IsCP M) : IsCP (L.comp M) :=
  fun r _ A h => hL r (fun i j => M (A i j)) (hM r A h)

theorem IsCP.pow (hL : IsCP L) (n : ℕ) : IsCP (L ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isCP_id ι
  | succ n ih => rw [pow_succ']; exact hL.comp ih

theorem isCP_sum {α : Type} (s : Finset α) (F : α → Obs ι →ₗ[ℂ] Obs ι)
    (h : ∀ i ∈ s, IsCP (F i)) : IsCP (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCP_zero ι
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The same Kraus operator acts on each block, giving one congruence. -/
theorem isCP_transition [DecidableEq ι] (V : Obs ι) : IsCP (transition V) := by
  classical
  intro r _ A h
  have e : cpBlock (fun i j => transition V (A i j)) =
      ((1 : Obs r) ⊗ₖ V)ᴴ * cpBlock A * ((1 : Obs r) ⊗ₖ V) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change (Vᴴ * A i j * V) a b = _
    simp [mul_apply, Fintype.sum_prod_type, cpBlock, one_apply, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  rw [e]
  exact h.conjTranspose_mul_mul_same _

/-- Pointwise limits preserve every finite positive amplification. -/
theorem isCP_of_tendsto {L : ℕ → Obs ι →ₗ[ℂ] Obs ι}
    (h : ∀ n, IsCP (L n)) (ht : ∀ X, Tendsto (fun n => L n X) atTop (𝓝 (M X))) :
    IsCP M := by
  classical
  intro r _ A hA
  letI : CStarAlgebra (Obs (r × ι)) := {}
  have t : Tendsto (fun n => cpBlock (fun i j => L n (A i j))) atTop
      (𝓝 (cpBlock (fun i j => M (A i j)))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact ((continuous_apply_apply i.2 j.2).tendsto _).comp (ht (A i.1 j.1))
  exact (le_of_tendsto_of_tendsto tendsto_const_nhds t
    (Eventually.of_forall fun n => (h n r A hA).nonneg)).posSemidef

end StationaryStates.Common
