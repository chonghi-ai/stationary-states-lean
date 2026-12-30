import StationaryStates.Common.UcpLrBoundary
import StationaryStates.Common.UcpLrSpeed
import StationaryStates.Common.UcpRenyiStrength

/-! B v4 Proposition A.2, finite volumes. The distance can be replaced
by any real lower bound, including when the new set is empty. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

def lrC1 (d R : ℕ) (C μ v J : ℝ) : ℝ :=
  2*C*lrC3 d μ*((R:ℝ)+1)^d*Real.exp (μ*R)*J / (μ*v)

variable {d q R : ℕ} {X D Y : Finset (Fin d → ℤ)} {μ v C J : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}

theorem originInteractionNorm_pos (h0 : Φ ∅ = 0) (hr : InteractionRange Φ R)
    (htr : InteractionTranslates Φ) (hne : Φ ≠ 0) : 0 < originInteractionNorm Φ := by
  obtain ⟨Z,hZ⟩ : ∃ Z, Φ Z ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show Z ≠ ∅ by rintro rfl; exact hZ h0)
  let w := fun W : Finset (Fin d → ℤ) => if z ∈ W then ‖Φ W‖ else 0
  have hp : 0 < w Z := by rw [show w Z = ‖Φ Z‖ from if_pos hz]; exact norm_pos_iff.mpr hZ
  have hu := Finset.single_le_sum (f := w) (fun _ _ => by unfold w; split <;> simp)
    (Finset.mem_powerset.mpr (Finset.Subset.refl Z))
  exact hp.trans_le (hu.trans (originInteractionNorm_strength Φ hr htr Z z))

theorem lrC1_pos (R : ℕ) (hd : 1 ≤ d) (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v) (hj : 0 < J) :
    0 < lrC1 d R C μ v J := by
  have hc := zero_lt_one.trans_le hC
  have hc3 := zero_lt_one.trans_le (lrC3_ge_one hd hμ)
  unfold lrC1
  positivity

theorem FiniteLR0.evolution (hl : FiniteLR0 Φ C μ v) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v)
    (hr : InteractionRange Φ R) (hj : SiteStrength Φ J) (hJ : 0 ≤ J)
    (hX : X ⊆ D) (h : D ⊆ Y) (r : ℝ) (hz : ∀ y ∈ Y \ D, ∀ x ∈ X, r ≤ dist y x)
    (t : ℝ) (A : LocalObs X q) :
    let P := regionEmbed (hX.trans h) q A
    ‖boxEvolution (boxHamiltonian Y q Φ) t P -
      boxEvolution (regionEmbed h q (boxHamiltonian D q Φ)) t P‖ ≤
      lrC1 d R C μ v J * (X.card : ℝ) * ‖A‖ * Real.exp ((μ/2)*(2*v*|t| - r)) := by
  intro P
  let B := 2*C*‖A‖ * (((R : ℝ)+1)^d * Real.exp (μ*R) *
    (J * ((X.card : ℝ) * (lrC3 d μ * Real.exp (-(μ/2)*r)))))
  have hp : 0 ≤ B := by
    have hc := zero_lt_one.trans_le hC
    have hc3 := zero_lt_one.trans_le (lrC3_ge_one hd hμ)
    unfold B
    positivity
  refine (lrRelativeOrbit_bound _ _ P (boxHamiltonian_hermitian Y q Φ hΦ) B (μ*v)
    hp (mul_pos hμ hv) ?_ t).trans_eq ?_
  · intro s
    refine (hl.boundary_estimate hΦ hd hq hC hμ hv hr hj hJ hX h r hz A s).trans_eq ?_
    unfold B
    ring
  · rw [show (μ/2)*(2*v*|t| - r) = -(μ/2)*r + μ*v*|t| by ring, Real.exp_add]
    unfold B lrC1
    ring

theorem FiniteLR0.finiteLR (hl : FiniteLR0 Φ C μ v) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v)
    (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ) :
    FiniteLR Φ (lrC1 d R C μ v (originInteractionNorm Φ)) (μ/2) (2*v) := by
  intro X D Y _ hX h r hz t A
  exact hl.evolution hΦ hd hq hC hμ hv hr (originInteractionNorm_strength Φ hr htr)
    (originInteractionNorm_nonneg Φ) hX h _ hz t A

end StationaryStates.Common
