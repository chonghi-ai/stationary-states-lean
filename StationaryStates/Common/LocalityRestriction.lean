import StationaryStates.Common.UcpCriterionScales
import StationaryStates.Common.SiteLimitModels

/-! The profile of B 3.3 acts on the completed algebra. B 6.2, 6.4 and
6.6 need every finite ambient algebra with exactly that profile. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Filter Topology

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {M : ℝ} {e : ℕ → ℝ}

theorem quasiSiteLocality.restrict (hl : quasiSiteLocality T e)
    (hc : SystemCompatible T) (hb : SystemBound T M) : SystemLocality T e := by
  intro Y D W hd hw x hx i hi hoff
  let I := quasiInclusion d q
  have ha : ‖quasiSite I T W x - quasiSite I T D x‖ ≤ e i :=
    hl.2.1 D W hd x hx i hi hoff
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans ha)
  intro A
  have hm := (quasiSite I T W x - quasiSite I T D x).le_of_opNorm_le ha
    (regionToAmbient I Y A)
  have ht {V : Finset (Fin d → ℤ)} (hxV : x ∈ V) (hV : V ⊆ Y) := quasiSite_region I quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hb hxV hV A
  rw [ContinuousLinearMap.sub_apply,ht (hd hx) hw,ht hx (hd.trans hw),
    ← map_sub,regionToAmbient_norm I quasiInclusion_norm (NeZero.pos q),
    regionToAmbient_norm I quasiInclusion_norm (NeZero.pos q)] at hm
  exact hm

theorem locality_same_profile (hc : SystemCompatible T) (hb : SystemBound T M)
    (h0 : ∀ j, 0 ≤ e j)
    (hs : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0)) :
    quasiSiteLocality T e ↔ SystemLocality T e :=
  ⟨fun hl => hl.restrict hc hb,
    fun hl => quasiSiteLocality_of_system T hc hb hl (siteWeight_tendsto d e h0 hs)⟩

theorem PrescribedScales.from_ambient {β : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q} {R : ℕ}
    {ω : QuasiLocal d q →L[ℂ] ℂ} {hω : QuasiState ω}
    (h : PrescribedScales β Φ R T hω) (hc : SystemCompatible T) (hb : SystemBound T M)
    (hm : Antitone e) (h0 : ∀ j, 0 ≤ e j)
    (hs : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0))
    (hl : quasiSiteLocality T e)
    {L : ℕ → ℕ} (hsc : ScaleCriterion d R (balanceVolume β Φ) e L)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hn : QuasiStationary T ν) :
    MidpointCriterion T β Φ e R L hn.1 hω :=
  h e hm h0 hs (hl.restrict hc hb) L hsc ν hn

end StationaryStates.Common
