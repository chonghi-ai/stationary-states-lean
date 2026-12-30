import StationaryStates.Common.OrbitBulkUniform
import StationaryStates.Common.OrbitSymmetry
import StationaryStates.Common.UcpRegion

/-! Uniformity over the translations of any fixed quasi-local test.
The shift need not preserve the finite flow. Only the observation box
and the size of the shifted input enter the comparison. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
    {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hg : ∀ Y D x, GKForm (T Y D x))
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hP : QuasiDynamics T P)
    {t₀ : ℝ} (ht₀ : 1 ≤ t₀)

theorem halfBox_shift_rep {n R : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ latticeBox d n) (A : LocalObs (latticeBox d R) q) :
    let ι := quasiInclusion d q
    ∃ B : LocalObs (latticeBox d (n+R)) q,
      ι (n+R) B = latticeShift ι x (ι R A) ∧ ‖B‖ = ‖A‖ := by
  intro ι
  let B := regionEmbed (shiftRegion_box (R := R) hx) q
    (interactionTransport (latticeBox d R) (-x) q A)
  have h : ι (n+R) B = latticeShift ι x (ι R A) := by
    rw [← regionToAmbient_box ι quasiInclusion_comp R A,
      latticeShift_region ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),
      regionToAmbient_eq ι quasiInclusion_comp (shiftRegion_box hx)]
  refine ⟨B,h,?_⟩
  rw [← quasiInclusion_norm (n+R) B, h, latticeShift_norm ι quasiInclusion_norm
    quasiInclusion_comp (quasiInclusion_dense d q), quasiInclusion_norm]

include hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay hP ht₀

theorem quasiFlow_shift_uniform (W : QuasiLocal d q) {ε : ℝ} (hε : 0 < ε) :
    let ι := quasiInclusion d q
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ latticeBox d n, ∀ t ∈ Set.Icc 0 t₀,
      ‖P t (latticeShift ι x W) - ambientFlow ι T (2*n) t (latticeShift ι x W)‖ < ε := by
  intro ι
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨R,A,hA⟩ := denseBoxes_approx ι (quasiInclusion_dense d q) W hε'
  filter_upwards [quasiFlow_bulk_uniform hc hb hl hs h1 he0 hg hq hd hM
    K c hK hct hdecay hP ht₀ R ‖A‖ hε'] with n h x hx t ht
  obtain ⟨B,hB,hB'⟩ := halfBox_shift_rep hx A
  let U := P t - ambientFlow ι T (2*n) t
  have hu : ‖U‖ ≤ 2 := (norm_sub_le _ _).trans ((add_le_add
    (hP.2.2.2.2.2.1 t ht.1).2.2 (ambientFlow_ucp ι quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q) T hc hb hg (2*n) ht.1).2.2).trans_eq
      (by norm_num))
  have hsmall : ‖U (latticeShift ι x (ι R A))‖ < ε/3 := by
    rw [← hB]
    exact h B hB'.le t ht
  have htail : ‖U (latticeShift ι x (W - ι R A))‖ < 2 * (ε/3) := by
    refine (U.le_of_opNorm_le hu _).trans_lt (mul_lt_mul_of_pos_left ?_ (by norm_num))
    rw [latticeShift_norm ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),
      ← dist_eq_norm,dist_comm]
    exact hA
  change ‖U (latticeShift ι x W)‖ < ε
  rw [← sub_add_cancel W (ι R A),map_add,map_add]
  exact (norm_add_le _ _).trans_lt ((add_lt_add htail hsmall).trans_eq (by ring))

end StationaryStates.Common
