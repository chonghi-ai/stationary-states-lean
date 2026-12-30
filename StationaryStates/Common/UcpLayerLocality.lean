import StationaryStates.Common.UcpLayerOscillation

/-! The distant logarithm and the passage to a larger finite volume
consume one and two oscillation bounds respectively. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d q : ℕ} [NeZero q] (T : FiniteSystem d q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    {e : ℕ → ℝ} {M : ℝ} (hc : SystemCompatible T) (hb : SystemBound T M)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (hl : quasiSiteLocality T e)
    {Λ W : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {ℓ : ℕ}

include hμ hc hb hs h1 hl in
theorem layer_far (Z : LocalObs (Λ \ latticeBall ℓ x) q) :
    let I := quasiInclusion d q
    let A := regionToAmbient I (Λ \ latticeBall ℓ x) Z
    ‖μ (siteLimit I T x A)‖ ≤ e (ℓ+1) * realOscillation A := by
  intro I A
  have hf : ∀ z ∈ Λ \ latticeBall ℓ x, ((ℓ+1:ℕ):ℝ) ≤ dist x z := by
    intro z hz
    rw [dist_comm]
    exact farBall_outside (i := ℓ+1) (Finset.mem_sdiff.mp hz).2
  exact (hμ.apply_le _).trans (quasiFar_infinite T hc hb hs h1 hl (by omega) hf Z).2

include hμ hc hb h1 hl in
theorem layer_outer (hx : x ∈ W) (hw : latticeBall ℓ x ⊆ W) (A : QuasiLocal d q) :
    let I := quasiInclusion d q
    ‖μ (siteLimit I T x A) - μ (quasiSite I T W x A)‖ ≤ e (ℓ+1) * realOscillation A := by
  intro I
  let L := siteLimit I T x - quasiSite I T W x
  have he : ‖L‖ ≤ e (ℓ+1) := hl.2.2 W x hx (ℓ+1) (by omega)
    (fun _ hz => farBall_outside (i := ℓ+1) fun hm => hz (hw hm))
  have hv : L 1 = 0 := by
    unfold L
    rw [ContinuousLinearMap.sub_apply,
      quasiSiteLocality_limit_one T hc hb h1 hl,
      quasiSite_one I quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
        T hc hb hx h1,sub_zero]
  rw [← map_sub]
  exact (hμ.apply_le (L A)).trans ((realOscillation_bound L hv A).trans
    (mul_le_mul_of_nonneg_right he (realOscillation_nonneg _)))

include hc hb in
theorem layer_pairing (hx : x ∈ W) (g : Λ ⊆ W) (Y : LocalObs Λ q) :
    let I := quasiInclusion d q
    μ (quasiSite I T W x (regionToAmbient I Λ Y)) =
      ((hμ.density W).mat * T W W x (regionEmbed g q Y)).trace := by
  intro I
  rw [← regionToAmbient_comp I quasiInclusion_comp g,
    quasiSite_region I quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      T hc hb hx (Finset.Subset.refl W), hμ.density_pair]

theorem layer_real_estimate {E : Type} [CStarAlgebra E] (ν : E →L[ℂ] ℂ)
    (L P : E →L[ℂ] E) (X Y Z : E) {s ε b c N : ℝ} (h1 : L 1 = 0)
    (h : X = -Y + Z + s • (1 : E)) (hz : ‖ν (L Z)‖ ≤ ε * b)
    (hy : ‖ν (L Y) - ν (P Y)‖ ≤ ε * c) (hp : -(ν (P Y)).re ≤ N) :
    (ν (L X)).re ≤ N + ε * (b+c) := by
  have hy' := (Complex.abs_re_le_norm _).trans hy
  rw [Complex.sub_re] at hy'
  rw [h,map_add L,map_add L,map_neg L,← Complex.coe_smul,map_smul,h1,smul_zero,add_zero,
    map_add,map_neg,Complex.add_re,Complex.neg_re]
  linarith only [hp,(abs_le.mp hy').1,(Complex.re_le_norm _).trans hz]

end StationaryStates.Common
