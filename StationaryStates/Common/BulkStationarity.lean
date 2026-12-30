import StationaryStates.Common.BulkStationaryPoint
import StationaryStates.Common.ScalarFlowIntegral

/-! A L907–910 and L944–949. Conditional scalar consequence of the bulk estimate. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

/-- The scalar data are arbitrary in time. Summability and differentiability
are proved before imposing the pointwise zero-sum condition. -/
theorem bulk_stationarity (d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ t₀ : ℝ) (hM₀ : 2 ≤ M₀) (ht₀ : 1 ≤ t₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ n : ℕ in atTop,
    let m := logCutoff n
    let k := bulkSteps d n
    let W := latticeBox d (n+2*m)
    let I := bulkInterior d n
    let J := bulkBoundary d n
    1 ≤ m ∧ ∃ hk : 1 ≤ k, ∃ hn : 2*m*k ≤ n,
    ∀ (L M : ↥I → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (G Q : (Fin d → ℤ) → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (B : LocalObs (latticeBox d (n-2*m*k)) q),
    let A := regionEmbed (origin_ball_mono (d := d)
      ((Nat.sub_le n (2*m*k)).trans (Nat.le_add_right n (2*m)))) q B
    let U := ∑ x, M x
    let V := ∑ x, L x
    (∀ x, BoxSupported
      (boundary_inner n m (boundary_radii n m (n-2*m*k) k hk (full_depth_size n m k hn).le).1
        (origin_ball_mono (d := d) (Nat.le_add_right n (2*m))) x) (M x)) →
    (∀ x, M x 1 = 0) →
    (∀ x, ‖(M x).toContinuousLinearMap‖ ≤ M₀) →
    (∀ x : ↥I, ‖(L x - G x.val).toContinuousLinearMap‖ ≤ e m) →
    (∀ x : ↥I, ‖(G x.val - M x).toContinuousLinearMap‖ ≤ e m) →
    (∀ v ∈ Set.Icc 0 t₀, ∀ P, ‖opExp v V P‖ ≤ ‖P‖) →
    (∀ v ∈ Set.Icc 0 t₀, ∀ P, ‖opExp v U P‖ ≤ ‖P‖) →
    (∀ x, ∀ v ∈ Set.Icc 0 t₀, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (ballSupport I m x)) P‖ ≤ ‖P‖) →
    (∀ y, ∀ hy : y ∈ J, BoxSupported
      (boundary_full_subset n m (Finset.mem_sdiff.mp hy).1) (Q y)) →
    (∀ y ∈ J, Q y 1 = 0) →
    (∀ y ∈ J, ‖(Q y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ J, ‖(G y - Q y).toContinuousLinearMap‖ ≤ e m) →
    (∀ y ∈ J, ‖(G y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ J, ∀ v ∈ Set.Icc 0 t₀, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y)) P‖ ≤ ‖P‖) →
    ∀ (ν : LocalObs W q →L[ℂ] ℂ), ‖ν‖ ≤ 1 →
    ∀ z : ℝ → (Fin d → ℤ) → ℂ,
    (∀ u ∈ Set.Icc 0 t₀, ∀ y ∈ I ∪ J, z u y = ν (G y (opExp u V A))) →
    (∀ u ∈ Set.Icc 0 t₀, ∀ j : ℕ, m < j → ∀ y ∈ boxShell d n j,
      ‖z u y‖ ≤ e j * ‖A‖) →
    let w := fun u => outerScalar d n m (z u)
    (∀ u ∈ Set.Icc 0 t₀,
      Summable (fun y => ‖w u y‖) ∧ Summable (fun y => ‖z u y‖) ∧
      HasDerivAt (fun v : ℝ => ν (opExp v V A)) (ν (V (opExp u V A))) u) ∧
    ((∀ u ∈ Set.Icc 0 t₀, (∑' y, z u y) = 0) →
      (∀ u ∈ Set.Icc 0 t₀,
        ν (V (opExp u V A)) =
          (∑ x : ↥I, ν ((L x - G x.val) (opExp u V A))) -
          (∑ y ∈ J, ν (G y (opExp u V A))) - (∑' y, w u y) ∧
        ‖ν (V (opExp u V A))‖ ≤ bulkDelta d M₀ t₀ e n * ‖A‖) ∧
      ∀ s ∈ Set.Icc 0 t₀, ‖ν (opExp s V A) - ν A‖ ≤ s * bulkDelta d M₀ t₀ e n * ‖A‖) := by
  filter_upwards [bulk_box_comparison d q hd hq M₀ t₀ hM₀ ht₀ K c hK hc e he hb] with n h
  intro m k W I J
  obtain ⟨hm, hk, hn, hcomp⟩ := h
  refine ⟨hm, hk, hn, ?_⟩
  intro L M G Q B A U V hT hT1 hM hLG hGM hL hU hF hQ h1 hQM hGQ hG hV ν hν z hz hsite w
  have bound := hcomp L M G Q B hT hT1 hM hLG hGM hL hU hF hQ h1 hQM hGQ hG hV
  have hb37 (u : ℝ) (hu : u ∈ Set.Icc 0 t₀) :=
    bound u hu (fun y => ‖z u y‖) (fun _ => norm_nonneg _) (hsite u hu)
  have point (u : ℝ) (hu : u ∈ Set.Icc 0 t₀) :=
    bulk_stationary_point d n L G (opExp u V A) ν hν (z u) (hz u hu) (hb37 u hu).1
  refine ⟨fun u hu => ⟨(point u hu).1, (point u hu).2.1, scalar_flow_deriv V A ν u⟩, ?_⟩
  intro hstat
  have signed (u : ℝ) (hu : u ∈ Set.Icc 0 t₀) := (point u hu).2.2 (hstat u hu)
  have hbound (u : ℝ) (hu : u ∈ Set.Icc 0 t₀) :
      ‖ν (V (opExp u V A))‖ ≤ bulkDelta d M₀ t₀ e n * ‖A‖ :=
    (signed u hu).2.trans (hb37 u hu).2
  refine ⟨fun u hu => ⟨(signed u hu).1, hbound u hu⟩, ?_⟩
  intro s hs
  rw [mul_assoc]
  exact scalar_flow_integral_bound V A ν s _ hs.1
    (fun u hu => hbound u ⟨hu.1, hu.2.trans hs.2⟩)

end StationaryStates.Common
