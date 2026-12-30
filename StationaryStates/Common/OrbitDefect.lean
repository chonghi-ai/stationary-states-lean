import StationaryStates.Common.OrbitCompact

/-! Proposition 9.1 as an explicit analytic input. A real-valued integral
bound alone would allow the convention that the integral of a
non-integrable function is zero. We include integrability. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

def QuasiTestBound (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ν : QuasiLocal d q →L[ℂ] ℂ) (W : QuasiLocal d q) (e c : ℝ) : Prop :=
  IntegrableOn (fun s => ‖ν (P s W)‖^2) (Set.Ioi (0 : ℝ)) ∧
  (∫ s in Set.Ioi (0 : ℝ), ‖ν (P s W)‖^2) ≤ 2^(d+1) * e * c^2

variable {T : FiniteSystem d q} (hP : QuasiDynamics T P)
include hP

theorem quasiTestBound_of_finite {W : QuasiLocal d q} {e c : ℝ}
    (hb : ∀ u : ℝ, 1 ≤ u → (∫ s in (0 : ℝ)..u, ‖ν (P s W)‖^2) ≤ 2^(d+1) * e * c^2) :
    QuasiTestBound P ν W e c :=
  orbit_l2_of_finite (quasiFlow_test_uniform hP ν W).continuousOn hb

theorem QuasiCluster.zero_test (h : QuasiCluster P ν ω) {W : QuasiLocal d q} {e c : ℝ}
    (hb : QuasiTestBound P ν W e c) : ω W = 0 :=
  h.eval W (quasiFlow_test_decay hP ν W hb.1)

theorem QuasiCluster.zero_translated (h : QuasiCluster P ν ω)
    (htr : QuasiTranslation P) (hν : QuasiInvariant ν)
    (W : (Fin d → ℤ) → QuasiLocal d q → QuasiLocal d q) (hc : Continuous (W 0))
    (hs : ∀ x A, latticeShift (quasiInclusion d q) x (W 0 A) =
      W x (latticeShift (quasiInclusion d q) x A))
    (e : ℝ) (c : ℝ → ℝ)
    (hb : ∀ (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q),
      QuasiTestBound P ν (W 0 (regionToAmbient (quasiInclusion d q) Y A)) e (c ‖A‖))
    (x : Fin d → ℤ) (A : QuasiLocal d q) : ω (W x A) = 0 := by
  let ι := quasiInclusion d q
  have hz : (fun B => ω (W 0 B)) = fun _ => 0 := by
    apply (quasiInclusion_dense d q).denseRange_val.equalizer (ω.continuous.comp hc) continuous_const
    funext z
    obtain ⟨n,B,hB⟩ := Set.mem_iUnion.mp z.property
    change ω (W 0 (z : QuasiLocal d q)) = 0
    rw [← hB, ← regionToAmbient_box ι quasiInclusion_comp n B]
    exact h.zero_test hP (hb _ B)
  have hi : latticeShift ι x (latticeShift ι (-x) A) = A := by
    simpa only [neg_neg] using latticeShift_inverse ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q) (-x) A
  have hh := h.invariant htr hν x (W 0 (latticeShift ι (-x) A))
  rw [hs, hi] at hh
  exact hh.trans (congrFun hz _)

end StationaryStates.Common
