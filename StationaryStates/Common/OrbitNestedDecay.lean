import StationaryStates.Common.OrbitSmallResponse
import StationaryStates.Common.OrbitRegularized
import StationaryStates.Common.NestedTransfer

/-! B Proposition 6.6, from decay of the summed production to vanishing
of each site functional. The selected observation radii may vary arbitrarily
provided that the outer box contains the inner box. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)

def NestedDecay : Prop :=
  ∀ (μ : QuasiLocal d q →L[ℂ] ℂ) (hμ : QuasiState μ), QuasiStationary T μ →
    EntropySize β Φ hμ (gibbsVolumeRate q β (originInteractionNorm Φ) + 1) →
    ∃ ℓ : ℕ → ℕ, ∃ Θ : ℕ → ℝ, Tendsto Θ atTop (𝓝 0) ∧
      ∀ i, let D := latticeBox d (i + ℓ i)
        (∑ x ∈ latticeBox d i, nestedEntropy T β Φ D (hμ.density D) x) ≤ Θ i

variable (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    {b : ℝ} (hsmall : FiniteRateBound T β Φ b)
    (hμp : ∀ Y, Y.Nonempty → (hμ.density Y).mat.PosDef)
    (ℓ : ℕ → ℕ) (Θ : ℕ → ℝ) (hΘ : Tendsto Θ atTop (𝓝 0))
    (havg : ∀ i, let D := latticeBox d (i + ℓ i)
      (∑ x ∈ latticeBox d i, nestedEntropy T β Φ D (hμ.density D) x) ≤ Θ i)

include hc hb hsmall hμp havg

theorem nested_site_local (x : Fin d → ℤ) (i r : ℕ) (hx : x ∈ latticeBox d i)
    (hr : r ≤ i) (A : LocalObs (latticeBox d r) q) :
    let ι := quasiInclusion d q
    ‖μ (quasiSite ι T (latticeBox d (i + ℓ i)) x (ι r A))‖ ≤
      b * Real.sqrt (Θ i) * ‖A‖ := by
  intro ι
  let D := latticeBox d (i + ℓ i)
  have hi : latticeBox d i ⊆ D := latticeBox_mono (Nat.le_add_right i _)
  have hD := hμp D ⟨x,hi hx⟩
  have hle : nestedEntropy T β Φ D (hμ.density D) x ≤ Θ i :=
    (Finset.single_le_sum (f := fun y => nestedEntropy T β Φ D (hμ.density D) y)
      (fun y hy => (hsmall.2 D y (hi hy) _ hD).1) hx).trans (havg i)
  have hr' := hr.trans (Nat.le_add_right i (ℓ i))
  let B := regionEmbed (latticeBox_mono hr') q A
  have hw := (hsmall.2 D x (hi hx) _ hD).2 B
  rw [hμ.density_pair,regionToAmbient_box ι quasiInclusion_comp] at hw
  rw [← quasiInclusion_comp hr' A,quasiSite_apply ι quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense d q) T hc hb (hi hx) (Finset.Subset.refl D)]
  refine hw.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hsmall.1)
    ?_ (norm_nonneg _) (mul_nonneg hsmall.1 (Real.sqrt_nonneg _)))
  exact (regionEmbed_norm _ (NeZero.pos q) A).le

include hp hΘ in
theorem site_of_nested_decay : QuasiSiteStationary T μ := by
  let ι := quasiInclusion d q
  have hn : Tendsto (fun i => i + ℓ i) atTop atTop :=
    tendsto_atTop_mono (f := fun i => i) (fun i => Nat.le_add_right i (ℓ i)) tendsto_id
  intro x
  suffices μ.comp (siteLimit ι T x) = 0 from fun A => DFunLike.congr_fun this A
  apply denseBoxes_ext ι (quasiInclusion_dense d q)
  intro r A
  have hs := (hp.2.2.2.2.2.2.1 x).comp ((siteBoxes_cofinal d).comp hn)
  have ha := ((ContinuousLinearMap.apply ℂ (QuasiLocal d q) (ι r A)).continuous.tendsto _).comp hs
  have hlim := ((μ.continuous.tendsto _).comp ha).norm
  have hz := (((Real.continuous_sqrt.tendsto 0).comp hΘ).const_mul b).mul_const ‖A‖
  rw [Real.sqrt_zero,mul_zero,zero_mul] at hz
  change μ (siteLimit ι T x (ι r A)) = 0
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto hlim hz
  filter_upwards [ambient_cover_eventually ({x} : Finset (Fin d → ℤ)),eventually_ge_atTop r]
    with i hx hr
  exact nested_site_local T β Φ hμ hc hb hsmall hμp ℓ Θ havg x i r
    (hx (Finset.mem_singleton_self _)) hr A

end StationaryStates.Common
