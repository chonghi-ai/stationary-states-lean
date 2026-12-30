import StationaryStates.Common.OrbitBallMoving
import StationaryStates.Common.OrbitLindbladTests

/-! A Section 6 Step 2, with the finite Proposition 5.3 bound as the
only entropy-production input. The limiting test ranges over the full algebra. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)
    (hstat : QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν)
    {x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} (hx : x ∈ D)


variable (hh : ∀ (Y : Finset (Fin d → ℤ)) y (hy : y ∈ Y),
    BoxHalfEstimate β κ (boxHamiltonian Y q Φ) (boxHamiltonian_hermitian Y q Φ hΦ)
      (outerSpin F hy))

include hβ hq hR hr htr hf hF hstat hh

theorem regularized_defect_zero (x : Fin d → ℤ) (a : α) (r : ℝ)
    {C : QuasiLocal d q} {B : ∀ n, LocalObs (latticeBall n x) q}
    (hB : Tendsto (fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x) (B n))
      atTop (𝓝 C)) :
    Tendsto (fun n => ((regularizedRestriction β Φ hΦ hν (latticeBall n x)).mat *
      (B n * ballDefectSpin β κ Φ F x n a r - ballDefectSpin (-β) κ Φ F x n a r * B n)).trace)
        atTop (𝓝 0) := by
  obtain ⟨hp,_,he⟩ := ballEntropy_decay β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF hν hstat x
  have hs := (Real.continuous_sqrt.tendsto 0).comp he
  have hl := (hs.const_mul (2 * defectConstant β r)).mul (quasiApprox_ball_norm hB)
  rw [Real.sqrt_zero,mul_zero,zero_mul] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hp] with n hn
  exact (hh _ x (ball_center x n)).trace_test hκ _ hn a
    (regionEmbed_hermitian _ q _ (hF x a)) r (B n)

include hd hν in
theorem translated_half_shift :
    QuasiHalfShift β κ Φ F ν := by
  intro x a r C
  obtain ⟨B,hB⟩ := quasiApprox_ball x C
  have hp := ballDefectSpin_tendsto β κ hκ Φ hΦ F hq R hR hr htr x a r
  have hm := ballDefectSpin_tendsto (-β) κ hκ Φ hΦ F hq R hR hr htr x a r
  let W := fun n => B n * ballDefectSpin β κ Φ F x n a r -
    ballDefectSpin (-β) κ Φ F x n a r * B n
  have hw : Tendsto (fun n => regionToAmbient (quasiInclusion d q) (latticeBall n x) (W n))
      atTop (𝓝 (C * defectSpin β κ Φ F x a r - defectSpin (-β) κ Φ F x a r * C)) := by
    simp only [W,map_sub,map_mul]
    exact (hB.mul hp).sub (hm.mul hB)
  rw [← sub_eq_zero,← map_sub]
  exact tendsto_nhds_unique (regularizedRestriction_moving β Φ hΦ hd hν hw)
    (regularized_defect_zero β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF hν hstat hh x a r hB)

end StationaryStates.Common
