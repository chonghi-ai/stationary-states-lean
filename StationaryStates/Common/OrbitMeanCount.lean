import StationaryStates.Common.OrbitMeanSite

/-! Count translates with defect at least h using the square response
bound and the total entropy production in the doubled box. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {β : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics T P) (ht : QuasiTranslation P)
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M) (hcov : SystemShift T)
open scoped Classical

variable {a b h : ℝ} {n N : ℕ} {U : QuasiLocal d q}
    (hsmall : FiniteRateBound T β Φ b) (hN : 2*n ≤ N) (hh : 0 < h)
    (ha : ShiftedSiteApprox T U a (h/4) n N)
    (hw : ∀ x, ω (latticeShift (quasiInclusion d q) x U) = 0)
    (z : Fin d → ℤ)
    (hμ : QuasiState (midpointState (ν.comp (latticeShift (quasiInclusion d q) z)) ω))
    (hσ : (hμ.density (latticeBox d N)).mat.PosDef)

include hsmall hN hh ha hw hσ

theorem mean_point_count {x : Fin d → ℤ} (hx : x ∈ latticeBox d n)
    (hx' : x+z ∈ defectSet ν U h) :
    (h/4)^2 ≤ (b*a)^2 * boxEP T β Φ hμ N x := by
  let ι := quasiInclusion d q
  let V := latticeShift ι x U
  let μ := midpointState (ν.comp (latticeShift ι z)) ω
  have hhalf : h/2 ≤ ‖μ V‖ := by
    change h ≤ ‖ν (latticeShift ι (x+z) U)‖ at hx'
    rw [add_comm x z,← latticeShift_add ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q)] at hx'
    unfold μ V
    rw [midpointState_apply,ContinuousLinearMap.comp_apply,hw,add_zero,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith only [hx']
  obtain ⟨B,hB,he⟩ := ha x hx
  let D := latticeBox d N
  let W := ι N (T D D x B)
  have ht : ‖μ W - μ V‖ < h/4 := by
    rw [← map_sub]
    exact (hμ.apply_le _).trans_lt he
  have hlow : h/4 ≤ ‖μ W‖ := by
    rw [norm_sub_rev] at ht
    linarith only [hhalf,ht,norm_sub_norm_le (μ V) (μ W)]
  have hs := hsmall.2 D x (latticeBox_mono (show n ≤ N by omega) hx) _ hσ
  have hu := hs.2 B
  rw [hμ.density_pair,regionToAmbient_box ι quasiInclusion_comp,hB] at hu
  apply (pow_le_pow_left₀ (show 0 ≤ h/4 by positivity) (hlow.trans hu) 2).trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt hs.1,boxEP]
  ring

theorem mean_count :
    siteCount (defectSet ν U h) n z * (h/4)^2 ≤ (b*a)^2 * boxJ T β Φ hμ (2*n) N := by
  let I := (latticeBox d n).filter (fun x => x + z ∈ defectSet ν U h)
  have hI : I ⊆ latticeBox d (2*n) := (Finset.filter_subset _ _).trans
    (latticeBox_mono (show n ≤ 2*n by omega))
  rw [siteCount_box,boxJ, Finset.mul_sum]
  calc
    (I.card : ℝ) * (h/4)^2 = ∑ _ ∈ I, (h/4)^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ I, (b*a)^2 * boxEP T β Φ hμ N x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
      exact mean_point_count hsmall hN hh ha hw z hμ hσ hx hx'
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hI
      intro x hx _
      exact mul_nonneg (sq_nonneg _) (hsmall.2 _ x (latticeBox_mono hN hx) _ hσ).1

end StationaryStates.Common
