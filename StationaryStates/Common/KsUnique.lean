import StationaryStates.Common.KsMajorant

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {J M : ℝ} {r : ℝ → ℝ} {μ : SpinMeasure} {v w : ℝ → SpinMeasure}
  (hv : KsForward J r μ v) (hw : KsForward J r μ w)
  (hm : 0 < M) (hr : ∀ x η, |r (isingDelta J x η)| ≤ M)

include hv hw hm hr in
theorem ksShort {a t : ℝ} (ha : 0 ≤ a) (he : v a = w a)
    (ht : a ≤ t) (hs : t ≤ a + 1/(72*M)) : v t = w t := by
  have hs' : t-a ≤ 1/(72*M) := by linarith
  have hl := (le_div_iff₀ (by positivity : 0 < 72*M)).mp hs'
  have hd := sub_nonneg.mpr ht
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*(18*M)*(t-a) by positivity) (by linarith)
  apply ksAverage_ext
  intro Y f
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hlim' := hlim.const_mul (2*‖f‖*2^Y.card)
  rw [mul_zero] at hlim'
  apply ge_of_tendsto hlim'
  refine Eventually.of_forall (fun n => ?_)
  have hch : ((Y.card+n).choose n : ℝ) ≤ (2:ℝ)^(Y.card+n) := by
    exact_mod_cast Nat.choose_le_two_pow (Y.card+n) n
  refine (ksTaylor_bound hv hw hm hr ha he n Y.card Y f (by omega) t ht).trans ?_
  calc
    _ ≤ 2*‖f‖*2^(Y.card+n)*(18*M)^n*(t-a)^n := by gcongr
    _ = _ := by simp only [pow_add,mul_pow]; ring

include hv hw in
theorem ksForward_unique {t : ℝ} (ht : 0 ≤ t) : v t = w t := by
  obtain ⟨K,hK,hb⟩ := ksRateBound J r
  let δ := 1/(72*K)
  have hd : 0 < δ := by unfold δ; positivity
  have step (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ n*δ → v u = w u := by
    induction n with
    | zero =>
      intro u hu hu'
      simp only [Nat.cast_zero,zero_mul] at hu'
      rw [le_antisymm hu' hu,hv.1,hw.1]
    | succ n ih =>
      intro u hu hu'
      by_cases h : u ≤ n*δ
      · exact ih u hu h
      · have hn : 0 ≤ n*δ := by positivity
        exact ksShort hv hw hK hb hn (ih _ hn le_rfl) (le_of_not_ge h)
          (by simpa only [Nat.cast_succ,add_mul,one_mul] using hu')
  obtain ⟨n,hn⟩ := exists_nat_ge (t/δ)
  exact step n t ht ((div_le_iff₀ hd).mp hn)

end StationaryStates.Common
