import StationaryStates.Common.SiteLimitInterior

/-! B Lemma 8.2. Exterior bulk against the full small box at arbitrary time. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q r N m : ℕ} {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (hg : ∀ Y D x, GKForm (T Y D x))
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hM : 2 ≤ M) (hmono : Antitone e) (he0 : ∀ j, 0 ≤ e j)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

def comparisonD1 (d N m r : ℕ) (M t : ℝ) (e : ℕ → ℝ) : ℝ :=
  2 * ((latticeBox d (N+m)).card : ℝ) *
    (e m + M * boundaryWeight d m M t ((N-r)/(2*m)))

theorem comparisonD1_formula (d N m r : ℕ) (M t : ℝ) (e : ℕ → ℝ) :
    let k := (N-r)/(2*m)
    comparisonD1 d N m r M t e = 2 * ((latticeBox d (N+m)).card : ℝ) *
      (e m + M * (((4 * (m : ℝ) + 1)^d * M * t)^k / (k.factorial : ℝ))) := rfl

theorem comparisonD2_formula (d N m : ℕ) (e : ℕ → ℝ) :
    shellD2 d N m e =
      ∑' j : ℕ, if m < j then 2 * (d : ℝ) * (2 * (N : ℝ) + 2 * j + 1)^(d-1) * e j else 0 :=
  rfl

include hc hb hl hs h1 hg hd hq hM hmono he0 hK hct hdecay

set_option maxHeartbeats 1200000 in
theorem interior_full_comparison (hm : 1 ≤ m) (hN : r+2*m ≤ N)
    (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ H : ℕ in atTop, ∃ hH : N ≤ H,
    ‖interiorTrajectory T A H ((show r ≤ N by omega).trans hH) t -
      regionEmbed (latticeBox_mono hH) q (fullTrajectory T A N (by omega) t)‖ ≤
      t * ‖A‖ * (comparisonD1 d N m r M t e + shellD2 d N m e) := by
  filter_upwards [eventually_ge_atTop (N + 2*m), tendsto_atTop.mp (bulkInterior_cofinal d hd)
    (latticeBox d (N+m))] with H hY hS
  have hr : r ≤ N := by omega
  have hH : N ≤ H := by omega
  refine ⟨hH, ?_⟩
  let W := latticeBox d N
  let Y := latticeBox d H
  have hWY : W ⊆ Y := latticeBox_mono hH
  have hlink := system_flow_embed T hc hWY W (fun _ => W) (fun x => x)
    (fun _ _ => Finset.Subset.refl W) (fun _ hx => hx) t (regionEmbed (latticeBox_mono hr) q A)
  rw [regionEmbed_trans] at hlink
  have h := system_outer_comparison d q r hd hq M K c hM hK hct e hmono he0 hdecay
    N m hm hN Y (bulkInterior d H) (latticeBox_mono hY) hS (ambientInterior_sub d H)
    T hs h1 hb hc hl A t ht (system_gk_contracts hg _ _ _ _ _)
  unfold interiorTrajectory fullTrajectory
  rw [← hlink]
  refine h.2.2.2.trans ?_
  rw [regionEmbed_norm _ hq A]
  exact le_rfl

end StationaryStates.Common
