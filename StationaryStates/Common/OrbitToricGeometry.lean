import StationaryStates.Common.OrbitToricPauli

/-! The star and face supports are two orientations of a unit triangle.
The supporting region determines both the orientation and the center. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def toricE (j : Bool) : ToricSite := if j then ![0,1] else ![1,0]

def toricTip (b : Bool) (x : ToricSite) (j : Bool) : ToricSite :=
  if b then x - toricE j else x + toricE (!j)

def toricSupport (b : Bool) (x : ToricSite) : Finset ToricSite :=
  {x,toricTip b x false,toricTip b x true}

theorem toricSupport_center (b : Bool) (x : ToricSite) : x ∈ toricSupport b x :=
  Finset.mem_insert_self _ _

theorem toricSupport_tip (b : Bool) (x : ToricSite) (j : Bool) :
    toricTip b x j ∈ toricSupport b x := by
  cases j <;> simp [toricSupport]

theorem toricTip_shift (v : ToricSite) (b : Bool) (x : ToricSite) (j : Bool) :
    toricTip b x j + v = toricTip b (x+v) j := by
  unfold toricTip
  split <;> abel

theorem toricSupport_shift (v : ToricSite) (b : Bool) (x : ToricSite) :
    shiftRegion v (toricSupport b x) = toricSupport b (x+v) := by
  simp only [toricSupport,shiftRegion,Finset.image_insert,Finset.image_singleton,
    sub_neg_eq_add,toricTip_shift]

def toricLevel (x : ToricSite) : ℤ := x 0 + x 1

theorem toricLevel_tip (b : Bool) (x : ToricSite) (j : Bool) :
    toricLevel (toricTip b x j) = toricLevel x + (if b then -1 else 1) := by
  cases b <;> cases j <;> simp [toricTip,toricE,toricLevel] <;> omega

theorem toricLevel_mem {b : Bool} {x y : ToricSite} (hy : y ∈ toricSupport b x) :
    y = x ∨ toricLevel y = toricLevel x + (if b then -1 else 1) := by
  simp only [toricSupport,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (toricLevel_tip _ _ _)
  · exact Or.inr (toricLevel_tip _ _ _)

theorem toricSupport_mixed (x y : ToricSite) : toricSupport true x ≠ toricSupport false y := by
  intro he
  have ht (z : ToricSite) (hz : z ∈ toricSupport true x) :
      z = y ∨ toricLevel z = toricLevel y + 1 := toricLevel_mem (he ▸ hz)
  have hx : toricLevel x ≤ toricLevel y + 1 := by
    rcases ht x (toricSupport_center _ _) with rfl|h
    · omega
    · exact h.le
  have hy (j : Bool) : toricTip true x j = y := by
    refine (ht _ (toricSupport_tip true x j)).resolve_right ?_
    rw [toricLevel_tip,if_pos rfl]
    omega
  have heq := congrFun ((hy false).trans (hy true).symm) 0
  simp [toricTip,toricE] at heq

theorem toricSupport_same {b : Bool} {x y : ToricSite}
    (h : toricSupport b x = toricSupport b y) : x = y := by
  have hx := toricLevel_mem (show x ∈ toricSupport b y from h ▸ toricSupport_center b x)
  have hy := toricLevel_mem (show y ∈ toricSupport b x from h.symm ▸ toricSupport_center b y)
  by_contra hne
  have hx' := hx.resolve_left hne
  have hy' := hy.resolve_left (Ne.symm hne)
  cases b <;> omega

theorem toricSupport_injective :
    Function.Injective (fun p : Bool × ToricSite => toricSupport p.1 p.2) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  cases b <;> cases c
  · exact Prod.ext rfl (toricSupport_same h)
  · exact (toricSupport_mixed y x h.symm).elim
  · exact (toricSupport_mixed x y h).elim
  · exact Prod.ext rfl (toricSupport_same h)

theorem toricSupport_dist {b : Bool} {x y z : ToricSite}
    (hy : y ∈ toricSupport b x) (hz : z ∈ toricSupport b x) :
    dist z y ≤ ((1 : ℕ) : ℝ) := by
  rw [← mem_latticeBall,mem_latticeBall_iff_coord]
  intro a
  have h (w : ToricSite) (hw : w ∈ toricSupport b x) :
      w a = x a ∨ w a = x a + (if b then -1 else 1) := by
    simp only [toricSupport,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact Or.inl rfl
    all_goals cases b <;> fin_cases a <;> simp [toricTip,toricE,sub_eq_add_neg]
  have hu := h y hy
  have hv := h z hz
  cases b <;> omega

end StationaryStates.Common
