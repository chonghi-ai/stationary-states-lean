import StationaryStates.Common.SystemWindow
import StationaryStates.Common.RegionIsometry

/-! Compare the bulk evolution in a larger algebra with a genuinely smaller full-box flow. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem latticeBox_mono {d a b : ℕ} (h : a ≤ b) : latticeBox d a ⊆ latticeBox d b :=
  origin_ball_mono h

def interiorTrajectory {d q r : ℕ} (T : FiniteSystem d q) (A : LocalObs (latticeBox d r) q)
    (H : ℕ) (hr : r ≤ H) (t : ℝ) : LocalObs (latticeBox d H) q :=
  opExp t (∑ x ∈ bulkInterior d H, T (latticeBox d H) (latticeBox d H) x)
    (regionEmbed (latticeBox_mono hr) q A)

def fullTrajectory {d q r : ℕ} (T : FiniteSystem d q) (A : LocalObs (latticeBox d r) q)
    (N : ℕ) (hr : r ≤ N) (t : ℝ) : LocalObs (latticeBox d N) q :=
  opExp t (∑ x ∈ latticeBox d N, T (latticeBox d N) (latticeBox d N) x)
    (regionEmbed (latticeBox_mono hr) q A)

set_option maxHeartbeats 1000000 in
theorem volume_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ T : FiniteSystem d q, SystemSupport T → SystemKillsOne T → SystemBound T M₀ →
    SystemCompatible T → SystemLocality T e → ∀ A : LocalObs (latticeBox d r) q,
    ∀ H : ℕ, ∀ hH : 2*N ≤ H,
    ComparisonContracts T N (logCutoff N) (latticeBox d H) (bulkInterior d H)
      (cutWindow d M₀ N) → ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖interiorTrajectory T A H (hr.trans (by omega)) t -
      regionEmbed (latticeBox_mono (show N ≤ H by omega)) q (fullTrajectory T A N hr t)‖ ≤
      cutTheta d M₀ e N * ‖A‖ := by
  filter_upwards [system_window_comparison d q r hd hq M₀ K c hM₀ hK hc e hmono he hb,
    bulk_outer_cover d] with N hwin hcov
  obtain ⟨_, hN, hbound⟩ := hwin
  have hr : r ≤ N := by omega
  refine ⟨hr, ?_⟩
  intro T hs h1 hM hcomp hl A H hH hflow t ht
  obtain ⟨hY, hS, hSY⟩ := hcov H hH
  let W := latticeBox d N
  let Y := latticeBox d H
  have hWY : W ⊆ Y := latticeBox_mono (by omega)
  have hlink := system_flow_embed T hcomp hWY W (fun _ => W) (fun x => x)
    (fun _ _ => Finset.Subset.refl W) (fun _ hx => hx) t (regionEmbed (latticeBox_mono hr) q A)
  rw [regionEmbed_trans] at hlink
  have h := hbound Y (bulkInterior d H) hY hS hSY T hs h1 hM hcomp hl hflow A t ht
  have htotal := h.1.trans h.2
  unfold interiorTrajectory fullTrajectory
  rw [← hlink]
  refine htotal.trans ?_
  rw [regionEmbed_norm _ hq A]

end StationaryStates.Common
