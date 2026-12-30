import StationaryStates.Common.SiteLimitFar
import StationaryStates.Common.UcpAmbient

/-! The true finite-box generator and the corresponding finite sum of limiting generators. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator Topology
open Filter

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hd : 1 ≤ d)

theorem siteWeight_tendsto (d : ℕ) (e : ℕ → ℝ) (he0 : ∀ j, 0 ≤ e j)
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0)) :
    Tendsto e atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall he0) ?_ hsumm.tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [if_pos (by omega : 0 < j)]
  exact le_mul_of_one_le_left (he0 j) (one_le_pow₀ (by exact_mod_cast hj))

theorem bulkInterior_cofinal (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (bulkInterior d) atTop atTop := by
  have h : Tendsto (fun n : ℕ => n - logCutoff n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [bulk_depth_eventually d hd, bulkSteps_bounds d hd,
      logCutoff_tendsto.eventually (eventually_ge_atTop m)] with n hn hk hm
    have h1 : 1 ≤ bulkSteps d n := hk.1.trans hk.2.1
    have h2 := (Nat.mul_le_mul_left (2 * logCutoff n) h1).trans hn.1
    omega
  exact (siteBoxes_cofinal d).comp h

include hiso hcomp hdense hc hb hl he in
theorem siteInterior_sum_bound (n : ℕ) (hm : 1 ≤ logCutoff n) (hmn : logCutoff n ≤ n) :
    ‖(∑ x ∈ bulkInterior d n, siteLimit ι T x) - ambientGenerator ι T n‖ ≤
      ((bulkInterior d n).card : ℝ) * e (logCutoff n) := by
  rw [ambientGenerator, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ bulkInterior d n, e (logCutoff n) :=
      Finset.sum_le_sum fun x hx => siteLimit_ball_bound ι hiso hcomp hdense T hc hb hl he x hm
        (interior_ball_subset n (logCutoff n) hmn hx)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

include hiso hcomp hdense hc hb hl he hs h1 he0 hsumm hd in
theorem siteInterior_sum_tendsto (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    Tendsto (fun H => (∑ x ∈ bulkInterior d H, siteLimit ι T x) (ι n A))
      atTop (𝓝 (latticeGenerator ι T (ι n A))) := by
  simp only [ContinuousLinearMap.sum_apply]
  have ht := (latticeGenerator_summable ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n A).hasSum
  exact ht.comp (bulkInterior_cofinal d hd)

end StationaryStates.Common
