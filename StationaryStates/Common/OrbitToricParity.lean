import StationaryStates.Common.OrbitToricWord

/-! A star and a plaquette incur two equal signs, one for each edge
orientation. They therefore commute, including across volume boundaries. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def toricSign (x y : ToricSite) : ℂ := if x = y then -1 else 1

theorem toricSign_square (x y : ToricSite) : toricSign x y * toricSign x y = 1 := by
  unfold toricSign
  split <;> simp

theorem toricSign_sub (x y u : ToricSite) : toricSign (x-u) y = toricSign x (y+u) := by
  simp only [toricSign,sub_eq_iff_eq_add]

def toricParity (x y : ToricSite) : ℂ :=
  toricSign x y * toricSign x (y+toricE false) *
    toricSign x (y+toricE true) * toricSign x (y+toricE false+toricE true)

theorem toricParity_square (x y : ToricSite) : toricParity x y * toricParity x y = 1 := by
  have h (a b : ℂ) (ha : a*a = 1) (hb : b*b = 1) : a*b * (a*b) = 1 := by
    rw [mul_mul_mul_comm,ha,hb,one_mul]
  exact h _ _ (h _ _ (h _ _ (toricSign_square ..) (toricSign_square ..)) (toricSign_square ..))
    (toricSign_square ..)

variable {Y : Finset ToricSite} {x : ToricSite}

theorem toricEdge_sign (hx : x ∈ Y) (y : ToricSite) (i : Bool) :
    toricEdge Y x i true * toricEdge Y y i false =
      toricSign x y • (toricEdge Y y i false * toricEdge Y x i true) := by
  unfold toricSign
  by_cases he : x = y
  · subst y
    rw [if_pos rfl,neg_smul,one_smul,toricEdge_anti hx]
  · rw [if_neg he,one_smul,(toricEdge_disjoint (i := i) (j := i) (Or.inl he) Y true false).eq]

theorem toricPair_swap {A B C D : LocalObs Y 4} {p q r s : ℂ}
    (h₁ : A*C = p • (C*A)) (h₂ : A*D = q • (D*A))
    (h₃ : B*C = r • (C*B)) (h₄ : B*D = s • (D*B)) :
    (A*B)*(C*D) = (p*q*r*s) • ((C*D)*(A*B)) := by
  have h (X U V : LocalObs Y 4) (m n : ℂ)
      (hu : X*U = m • (U*X)) (hv : X*V = n • (V*X)) :
      X*(U*V) = (m*n) • ((U*V)*X) := by
    rw [← mul_assoc,hu,smul_mul_assoc,mul_assoc,hv,mul_smul_comm,smul_smul,mul_assoc]
  rw [mul_assoc,h _ _ _ _ _ h₃ h₄,mul_smul_comm,← mul_assoc,h _ _ _ _ _ h₁ h₂,
    smul_mul_assoc,smul_smul,mul_assoc (C*D) A B,mul_comm (r*s),← mul_assoc (p*q) r s]

theorem toricPair_sign (hx : toricSupport true x ⊆ Y) (y : ToricSite) (i : Bool) :
    toricPair Y true x i * toricPair Y false y i =
      toricParity x y • (toricPair Y false y i * toricPair Y true x i) := by
  have h₁ := toricEdge_sign (hx (toricSupport_center true x))
  have h₂ := toricEdge_sign (hx (toricSupport_tip true x i))
  have hs := toricPair_swap (h₁ y i) (h₁ (toricTip false y i) i)
    (h₂ y i) (h₂ (toricTip false y i) i)
  unfold toricPair
  rw [hs]
  congr 1
  cases i <;> simp only [toricTip,toricSign_sub,toricParity,Bool.not_true,Bool.not_false,
    if_true,Bool.false_eq_true,if_false]
  · rw [add_right_comm y (toricE true) (toricE false)]
    ring

theorem toricWord_mixed (hx : toricSupport true x ⊆ Y) (y : ToricSite) :
    Commute (toricWord Y true x) (toricWord Y false y) := by
  have hc {i j : Bool} (h : i ≠ j) :
      toricPair Y true x i * toricPair Y false y j =
        (1:ℂ) • (toricPair Y false y j * toricPair Y true x i) := by
    rw [one_smul]
    exact (toricPair_commute _ _ _ (Or.inl h)).eq
  have he := toricPair_swap (toricPair_sign hx y false) (hc (by decide : false ≠ true))
    (hc (by decide : true ≠ false)) (toricPair_sign hx y true)
  rw [mul_one,mul_one,toricParity_square,one_smul] at he
  exact he

theorem toricWord_commute {b c : Bool} {y : ToricSite}
    (hx : toricSupport b x ⊆ Y) (hy : toricSupport c y ⊆ Y) :
    Commute (toricWord Y b x) (toricWord Y c y) := by
  by_cases h : b = c
  · subst c
    have hp (i j : Bool) : Commute (toricPair Y b x i) (toricPair Y b y j) :=
      toricPair_commute Y x y (Or.inr rfl)
    exact ((hp _ _).mul_right (hp _ _)).mul_left ((hp _ _).mul_right (hp _ _))
  · cases b <;> cases c
    · exact (h rfl).elim
    · exact (toricWord_mixed hy x).symm
    · exact toricWord_mixed hx y
    · exact (h rfl).elim

end StationaryStates.Common
