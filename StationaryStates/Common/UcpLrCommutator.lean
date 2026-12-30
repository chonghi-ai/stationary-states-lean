import StationaryStates.Common.UcpTwirlRegion

/-! B v4 Appendix A, L2176–2221. Use LR₀ only for disjoint supports.
Overlap contributes a unit term to the spatial sum. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {X Z D Y : Finset (Fin d → ℤ)} {μ v C : ℝ}

def lrDoubleSum (μ : ℝ) (X Z : Finset (Fin d → ℤ)) : ℝ :=
  ∑ x ∈ X, ∑ z ∈ Z, Real.exp (-μ * dist x z)

def FiniteLR0 (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (C μ v : ℝ) : Prop :=
  ∀ {D X Z : Finset (Fin d → ℤ)} (hX : X ⊆ D) (hZ : Z ⊆ D), Disjoint X Z →
    ∀ (t : ℝ) (A : LocalObs X q) (B : LocalObs Z q),
      let T := boxEvolution (boxHamiltonian D q Φ) t (regionEmbed hX q A)
      ‖T * regionEmbed hZ q B - regionEmbed hZ q B * T‖ ≤
        C * ‖A‖ * ‖B‖ * Real.exp (μ*v*|t|) * lrDoubleSum μ X Z

theorem lrDoubleSum_nonneg (μ : ℝ) (X Z : Finset (Fin d → ℤ)) :
    0 ≤ lrDoubleSum μ X Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem lrDoubleSum_overlap (μ : ℝ) (h : ¬ Disjoint X Z) : 1 ≤ lrDoubleSum μ X Z := by
  obtain ⟨x,hx,hz⟩ := Finset.not_disjoint_iff.mp h
  have h1 := Finset.single_le_sum (f := fun z => Real.exp (-μ * dist x z))
    (fun _ _ => (Real.exp_pos _).le) hz
  simp only [dist_self, mul_zero, Real.exp_zero] at h1
  exact h1.trans (Finset.single_le_sum (f := fun y => ∑ z ∈ Z, Real.exp (-μ * dist y z))
    (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hx)

variable {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}

theorem FiniteLR0.outer_bound (hl : FiniteLR0 Φ C μ v) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v)
    (hX : X ⊆ D) (h : D ⊆ Y) (g : Z ⊆ Y) (t : ℝ) (A : LocalObs X q) (B : LocalObs Z q) :
    let T := boxEvolution (boxHamiltonian D q Φ) t (regionEmbed hX q A)
    ‖regionEmbed g q B * regionEmbed h q T - regionEmbed h q T * regionEmbed g q B‖ ≤
      2 * C * ‖A‖ * Real.exp (μ*v*|t|) * (‖B‖ * lrDoubleSum μ X (Z ∩ D)) := by
  intro T
  rw [norm_sub_rev]
  by_cases hd : Disjoint X (Z ∩ D)
  · have hz : Disjoint D (Z \ (Z ∩ D)) := Finset.disjoint_left.mpr fun _ ht hn =>
      (Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hn).1,ht⟩)
    refine (twirl_region_bound hq h g Finset.inter_subset_right Finset.inter_subset_left hz T
      (δ := C * ‖A‖ * Real.exp (μ*v*|t|) * lrDoubleSum μ X (Z ∩ D)) ?_ B).trans_eq (by ring)
    intro W
    exact (hl hX Finset.inter_subset_right hd t A W).trans_eq (by ring)
  · have hn : ‖regionEmbed h q T‖ = ‖A‖ := by
      rw [regionEmbed_norm h hq,
        boxEvolution_norm _ (boxHamiltonian_hermitian D q Φ hΦ), regionEmbed_norm hX hq]
    have he := commutator_norm_bound (regionEmbed h q T) (regionEmbed g q B)
    rw [hn, regionEmbed_norm g hq] at he
    have hp : 1 ≤ Real.exp (μ*v*|t|) := Real.one_le_exp_iff.mpr (by positivity)
    have hs := lrDoubleSum_overlap μ hd
    refine he.trans ?_
    calc
      _ ≤ 2 * ‖A‖ * ‖B‖ * (C * Real.exp (μ*v*|t|) * lrDoubleSum μ X (Z ∩ D)) :=
        le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hp) hs)
      _ = _ := by ring

end StationaryStates.Common
