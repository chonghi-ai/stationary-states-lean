import StationaryStates.Common.UcpFarModel
import StationaryStates.Common.OrbitRegionClosure

/-! B, Lemma 3.4. The support of the observable is an arbitrary set.
Use the same weight for all finite subregions and for the norm closure. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {e : ℕ → ℝ}

theorem quasiFarEstimate_closed (P : QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (r : ℝ) (hr : 0 ≤ r) (Y : Set (Fin d → ℤ))
    (h : ∀ D : Finset (Fin d → ℤ), (D : Set (Fin d → ℤ)) ⊆ Y →
      ∀ B : LocalObs D q, quasiFarEstimate P r (regionToAmbient (quasiInclusion d q) D B))
    {A : QuasiLocal d q} (ha : A ∈ quasiRegion q Y) : quasiFarEstimate P r A := by
  have all (c : ℝ) : ‖P A‖ ≤ r * ‖A - c • (1 : QuasiLocal d q)‖ := by
    let s := {X : QuasiLocal d q | ‖P X‖ ≤ r * ‖X - c • (1 : QuasiLocal d q)‖}
    have hs : IsClosed s := isClosed_le P.continuous.norm
      (continuous_const.mul (continuous_id.sub continuous_const).norm)
    refine closure_minimal (s := regionLocalSet q Y) (t := s) ?_ hs ha
    rintro _ ⟨D,hD,B,rfl⟩
    obtain ⟨_,_,ht⟩ := realOscillation_min (regionToAmbient (quasiInclusion d q) D B)
    exact (h D hD B).2.trans (mul_le_mul_of_nonneg_left (ht c) hr)
  obtain ⟨c,hc,_⟩ := realOscillation_min A
  exact ⟨by simpa using all 0, by rw [← hc]; exact all c⟩

def QuasiRegionFar (T : FiniteSystem d q) (e : ℕ → ℝ) : Prop :=
  let I := quasiInclusion d q
  ∀ (Y : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : ℕ), 1 ≤ i →
    (∀ y ∈ Y, (i : ℝ) ≤ dist x y) → ∀ A ∈ quasiRegion q Y,
    (∀ D, x ∈ D → quasiFarEstimate (quasiSite I T D x) (e i) A) ∧
      quasiFarEstimate (siteLimit I T x) (e i) A

theorem quasiSiteFar.region (h : quasiSiteFar T e) (he : ∀ i, 0 ≤ e i) :
    QuasiRegionFar T e := by
  intro Y x i hi hy A ha
  refine ⟨fun D hx => quasiFarEstimate_closed _ _ (he i) Y ?_ ha,
    quasiFarEstimate_closed _ _ (he i) Y ?_ ha⟩
  · exact fun Z hz B => (h Z x i hi (fun y hZ => hy y (hz hZ)) B).1 D hx
  · exact fun Z hz B => (h Z x i hi (fun y hZ => hy y (hz hZ)) B).2

end StationaryStates.Common
