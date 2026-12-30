import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

/-- A local representative agrees with its embeddings above some finite stage. -/
def boxTailSubalgebra (d q : ℕ) :
    StarSubalgebra ℂ (∀ n : ℕ, LocalObs (latticeBox d n) q) where
  carrier := {x | ∀ᶠ m in atTop, ∀ n (h : m ≤ n),
    regionEmbed (latticeBox_mono h) q (x m) = x n}
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with m hm hn
    intro n h
    rw [Pi.add_apply, Pi.add_apply, map_add, hm n h, hn n h]
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with m hm hn
    intro n h
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, hm n h, hn n h]
  algebraMap_mem' := by
    intro z
    exact Eventually.of_forall fun m n h => (regionEmbed (latticeBox_mono h) q).commutes z
  star_mem' := by
    intro x hx
    filter_upwards [hx] with m hm
    intro n h
    change regionEmbed _ q (star (x m)) = star (x n)
    rw [map_star, hm n h]

/-- Separate type to avoid endowing the local algebra with the product topology. -/
def BoxTail (d q : ℕ) := ↥(boxTailSubalgebra d q)

variable {d q : ℕ}

def boxTailRing (d q : ℕ) : Ring (BoxTail d q) :=
  inferInstanceAs (Ring ↥(boxTailSubalgebra d q))
attribute [instance] boxTailRing

def boxTailAlgebra (d q : ℕ) : Algebra ℂ (BoxTail d q) :=
  inferInstanceAs (Algebra ℂ ↥(boxTailSubalgebra d q))
attribute [instance] boxTailAlgebra

def boxTailStar (d q : ℕ) : StarRing (BoxTail d q) :=
  inferInstanceAs (StarRing ↥(boxTailSubalgebra d q))
attribute [instance] boxTailStar

def boxTailModule (d q : ℕ) : StarModule ℂ (BoxTail d q) :=
  inferInstanceAs (StarModule ℂ ↥(boxTailSubalgebra d q))
attribute [instance] boxTailModule

def boxEval (m : ℕ) : BoxTail d q →⋆ₐ[ℂ] LocalObs (latticeBox d m) q where
  toFun x := (show ↥(boxTailSubalgebra d q) from x).val m
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

theorem boxEval_eventual (x : BoxTail d q) :
    ∀ᶠ m in atTop, ∀ n (h : m ≤ n),
    regionEmbed (latticeBox_mono h) q (boxEval m x) = boxEval n x :=
  (show ↥(boxTailSubalgebra d q) from x).property

def boxRep {r : ℕ} (A : LocalObs (latticeBox d r) q) : BoxTail d q := by
  refine ⟨fun m => if h : r ≤ m then regionEmbed (latticeBox_mono h) q A else 0, ?_⟩
  filter_upwards [eventually_ge_atTop r] with m hm
  intro n hn
  rw [dif_pos hm, dif_pos (hm.trans hn), regionEmbed_trans]

theorem boxEval_rep {r m : ℕ} (h : r ≤ m) (A : LocalObs (latticeBox d r) q) :
    boxEval m (boxRep A) = regionEmbed (latticeBox_mono h) q A := by
  exact dif_pos h

end StationaryStates.Common
