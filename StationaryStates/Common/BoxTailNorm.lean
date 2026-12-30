import StationaryStates.Common.BoxTailAlgebra

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ}

def boxTailSize (x : BoxTail d q) : ℝ := limUnder atTop fun n => ‖boxEval n x‖

theorem boxTailSize_stable (hq : 1 ≤ q) (x : BoxTail d q) :
    ∀ᶠ n in atTop, ‖boxEval n x‖ = boxTailSize x := by
  filter_upwards [boxEval_eventual x] with n hn
  symm
  apply Tendsto.limUnder_eq
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (congrArg (norm ·) (hn m hm)).symm.trans (regionEmbed_norm _ hq _)

theorem boxTailSize_rep (hq : 1 ≤ q) {r : ℕ} (A : LocalObs (latticeBox d r) q) :
    boxTailSize (boxRep A) = ‖A‖ := by
  obtain ⟨m,he,hm⟩ := ((boxTailSize_stable hq (boxRep A)).and (eventually_ge_atTop r)).exists
  rw [← he, boxEval_rep hm, regionEmbed_norm _ hq]

variable [NeZero q]

theorem boxEval_norm_eventual (x : BoxTail d q) :
    ∀ᶠ n in atTop, boxTailSize x = ‖boxEval n x‖ :=
  (boxTailSize_stable (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) x).mono fun _ h => h.symm

def boxTailSemi (d q : ℕ) [NeZero q] : AddGroupSeminorm (BoxTail d q) where
  toFun := boxTailSize
  map_zero' := by
    obtain ⟨m,hm⟩ := (boxEval_norm_eventual (0 : BoxTail d q)).exists
    rw [hm, map_zero, norm_zero]
  add_le' x y := by
    obtain ⟨n,ha,hx,hy⟩ := ((boxEval_norm_eventual (x+y)).and
      ((boxEval_norm_eventual x).and (boxEval_norm_eventual y))).exists
    rw [ha,hx,hy,map_add]
    exact norm_add_le _ _
  neg' x := by
    obtain ⟨n,ha,hx⟩ := ((boxEval_norm_eventual (-x)).and (boxEval_norm_eventual x)).exists
    rw [ha,hx,map_neg,norm_neg]

def boxTailSemiring (d q : ℕ) [NeZero q] : SeminormedRing (BoxTail d q) where
  __ := (boxTailSemi d q).toSeminormedAddCommGroup
  __ := boxTailRing d q
  norm_mul_le x y := by
    change boxTailSize (x*y) ≤ boxTailSize x * boxTailSize y
    obtain ⟨n,ha,hx,hy⟩ := ((boxEval_norm_eventual (x*y)).and
      ((boxEval_norm_eventual x).and (boxEval_norm_eventual y))).exists
    rw [ha,hx,hy,map_mul]
    exact norm_mul_le _ _
attribute [instance] boxTailSemiring

theorem boxTail_norm_eval (x : BoxTail d q) :
    ∀ᶠ n in atTop, ‖x‖ = ‖boxEval n x‖ := boxEval_norm_eventual x

def boxTailNormAlgebra (d q : ℕ) [NeZero q] : NormedAlgebra ℂ (BoxTail d q) where
  norm_smul_le z x := by
    obtain ⟨n,ha,hx⟩ := ((boxTail_norm_eval (z • x)).and (boxTail_norm_eval x)).exists
    rw [ha,hx,map_smul,norm_smul]
attribute [instance] boxTailNormAlgebra

theorem boxTail_norm_star (x : BoxTail d q) : ‖star x‖ = ‖x‖ := by
  obtain ⟨n,ha,hx⟩ := ((boxTail_norm_eval (star x)).and (boxTail_norm_eval x)).exists
  rw [ha,hx,map_star,norm_star]

theorem boxTail_cstar (x : BoxTail d q) : ‖star x*x‖ = ‖x‖ * ‖x‖ := by
  obtain ⟨n,ha,hx⟩ := ((boxTail_norm_eval (star x*x)).and (boxTail_norm_eval x)).exists
  rw [ha,hx,map_mul,map_star,CStarRing.norm_star_mul_self]

end StationaryStates.Common
