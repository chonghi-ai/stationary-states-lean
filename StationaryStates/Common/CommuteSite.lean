import StationaryStates.Common.CommuteCoefficients

/-! B L719–727 in a common outer algebra. Locality is exact when every
added point has distance strictly greater than R. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {d : ℕ} {α : Type} [Fintype α] (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}

include hΦ in
theorem incidentHamiltonian_hermitian (h : D ⊆ Y) (x : Fin d → ℤ) :
    (incidentHamiltonian Φ Y D x).IsHermitian := by
  have hsum := regionEmbed_hermitian h q _ (boxHamiltonian_hermitian D q Φ hΦ)
  rw [embedded_hamiltonian_split Φ Y D x h] at hsum
  simpa only [add_sub_cancel_right] using
    hsum.sub (remoteHamiltonian_hermitian Φ Y D x hΦ h)

include hκ hΦ in
theorem site_coefficients_incident (hc : InteractionCommutes Φ) (h : D ⊆ Y) (hx : x ∈ D) :
    let H := regionEmbed h q (boxHamiltonian D q Φ)
    let U := incidentHamiltonian Φ Y D x
    let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr (h hx)) q (F x a)
    (∀ a s, boxJump β κ s H (S a) = boxJump β κ s U (S a)) ∧
      boxX β κ H S = boxX β κ U S ∧ boxK β κ H S = boxK β κ U S := by
  dsimp only
  rw [embedded_hamiltonian_split Φ Y D x h]
  have hu := incidentHamiltonian_hermitian q Φ hΦ h x
  have hb := remoteHamiltonian_hermitian Φ Y D x hΦ h
  have huB := incident_remote_commute Φ Y D x hc h
  have hs (a : α) := remote_site_commute Φ Y D x h (h hx) (F x a)
  exact ⟨fun a s => boxJump_drop_commuting β κ hκ hu huB (hs a) s,
    boxX_drop_commuting β κ hκ hu huB _ hs, boxK_drop_commuting β κ hκ hu hb huB _ hs⟩

include hκ hΦ in
theorem site_coefficients_eq_of_far {R : ℕ} (hr : InteractionRange Φ R)
    (hc : InteractionCommutes Φ) (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (hfar : ∀ z ∈ D' \ D, (R : ℝ) < dist z x) :
    let H' := regionEmbed g q (boxHamiltonian D' q Φ)
    let H := regionEmbed (h.trans g) q (boxHamiltonian D q Φ)
    let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr (g (h hx))) q (F x a)
    (∀ a s, boxJump β κ s H' (S a) = boxJump β κ s H (S a)) ∧
      boxX β κ H' S = boxX β κ H S ∧ boxK β κ H' S = boxK β κ H S := by
  have hlarge := site_coefficients_incident q β κ hκ Φ hΦ F hc g (h hx)
  dsimp only at hlarge
  rw [incidentHamiltonian_eq_of_far Φ Y D x hr h hfar] at hlarge
  obtain ⟨hj, hX, hK⟩ := site_coefficients_incident q β κ hκ Φ hΦ F hc (h.trans g) hx
  exact ⟨fun a s => (hlarge.1 a s).trans (hj a s).symm, hlarge.2.1.trans hX.symm,
    hlarge.2.2.trans hK.symm⟩

theorem outerSiteGen_eq_of_far {R : ℕ} (hr : InteractionRange Φ R)
    (hc : InteractionCommutes Φ) (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (hfar : ∀ z ∈ D' \ D, (R : ℝ) < dist z x) :
    outerSiteGen g (h hx) q β κ hκ Φ hΦ (F x) =
      outerSiteGen (h.trans g) hx q β κ hκ Φ hΦ (F x) := by
  obtain ⟨hj, _, hk⟩ := site_coefficients_eq_of_far q β κ hκ Φ hΦ F hr hc h g hx hfar
  apply LinearMap.ext
  intro A
  simp only [outerSiteGen, timeGen_apply, regionEmbed_trans, hj, hk]

theorem lindbladSystem_eq_of_far {R : ℕ} (hr : InteractionRange Φ R)
    (hc : InteractionCommutes Φ) (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (hfar : ∀ z ∈ D' \ D, (R : ℝ) < dist z x) :
    lindbladSystem q β κ hκ Φ hΦ F Y D' x = lindbladSystem q β κ hκ Φ hΦ F Y D x := by
  rw [lindbladSystem_valid _ _ _ _ _ _ _ g (h hx),
    lindbladSystem_valid _ _ _ _ _ _ _ (h.trans g) hx]
  exact outerSiteGen_eq_of_far q β κ hκ Φ hΦ F hr hc h g hx hfar

theorem clockSystem_eq_of_far (θ : ℝ) {R : ℕ} (hr : InteractionRange Φ R)
    (hc : InteractionCommutes Φ) (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (hfar : ∀ z ∈ D' \ D, (R : ℝ) < dist z x) :
    clockSystem q β κ hκ Φ hΦ F θ Y D' x = clockSystem q β κ hκ Φ hΦ F θ Y D x := by
  rw [clockSystem_valid _ _ _ _ _ _ _ θ g (h hx),
    clockSystem_valid _ _ _ _ _ _ _ θ (h.trans g) hx, outerSiteClock, outerSiteClock,
    outerSiteGen_eq_of_far q β κ hκ Φ hΦ F hr hc h g hx hfar]

end StationaryStates.Common
