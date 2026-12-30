import StationaryStates.Common.SiteNesting

/-! The two finite systems. The value at a malformed index is fixed to zero.
A support D and a site x use identical data in every ambient box Y. -/
noncomputable section
namespace StationaryStates.Common

variable {d : ℕ} {α : Type} [Fintype α] (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

def lindbladSystem : FiniteSystem d q := fun Y D x =>
  if hg : D ⊆ Y ∧ x ∈ D then outerSiteGen hg.1 hg.2 q β κ hκ Φ hΦ (F x)
  else 0

def clockSystem (θ : ℝ) : FiniteSystem d q := fun Y D x =>
  if hg : D ⊆ Y ∧ x ∈ D then outerSiteClock hg.1 hg.2 q β κ hκ Φ hΦ (F x) θ
  else 0

theorem lindbladSystem_valid {Y D : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ Y) (hx : x ∈ D) :
    lindbladSystem q β κ hκ Φ hΦ F Y D x = outerSiteGen h hx q β κ hκ Φ hΦ (F x) :=
  dif_pos (And.intro h hx)

theorem clockSystem_valid (θ : ℝ) {Y D : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ Y) (hx : x ∈ D) :
    clockSystem q β κ hκ Φ hΦ F θ Y D x = outerSiteClock h hx q β κ hκ Φ hΦ (F x) θ :=
  dif_pos (And.intro h hx)

theorem lindbladSystem_structural :
    let T := lindbladSystem q β κ hκ Φ hΦ F
    SystemSupport T ∧ SystemKillsOne T ∧ SystemCompatible T := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y D h x hx
    rw [lindbladSystem_valid _ _ _ _ _ _ _ h hx]
    exact (outerSiteGen_supported h hx q β κ hκ Φ hΦ (F x)).1
  · intro Y D h x hx
    rw [lindbladSystem_valid _ _ _ _ _ _ _ h hx]
    exact (outerSiteGen_supported h hx q β κ hκ Φ hΦ (F x)).2
  · intro Y W D h g x hx A
    rw [lindbladSystem_valid _ _ _ _ _ _ _ (g.trans h) hx,
      lindbladSystem_valid _ _ _ _ _ _ _ g hx]
    exact outerSiteGen_nested h g hx q β κ hκ Φ hΦ (F x) A

theorem clockSystem_structural (θ : ℝ) :
    let T := clockSystem q β κ hκ Φ hΦ F θ
    SystemSupport T ∧ SystemKillsOne T ∧ SystemCompatible T := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y D h x hx
    rw [clockSystem_valid _ _ _ _ _ _ _ θ h hx]
    exact (outerSiteClock_supported h hx q β κ hκ Φ hΦ (F x) θ).1
  · intro Y D h x hx
    rw [clockSystem_valid _ _ _ _ _ _ _ θ h hx]
    exact (outerSiteClock_supported h hx q β κ hκ Φ hΦ (F x) θ).2
  · intro Y W D h g x hx A
    rw [clockSystem_valid _ _ _ _ _ _ _ θ (g.trans h) hx,
      clockSystem_valid _ _ _ _ _ _ _ θ g hx]
    exact outerSiteClock_nested h g hx q β κ hκ Φ hΦ (F x) θ A

end StationaryStates.Common
