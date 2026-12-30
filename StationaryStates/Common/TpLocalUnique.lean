import StationaryStates.Common.TpUndo
import StationaryStates.Common.TpCZero
import StationaryStates.Common.TpGPair

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {D : Finset ToricSite} {ω ν : TpMean} {β : ℝ} {i j : TpIndex} {K : Finset TpIndex}
    {A B U : TpAlg}

theorem tpTilt_central (hx : TpExchange β ω) (hk : TpCover D K) :
    TpCentral D (tpTilt ω β K) :=
  tpCentral_cover hx (fun _ h j b => tpEdge_pair hk h j b)

theorem tpLocal_unique (hb : 0 < β) (ho : TpExterior D)
    (hw : ω 1 = 1) (hv : ν 1 = 1) (hx : TpExchange β ω) (hy : TpExchange β ν)
    (hA : tpLocal D A) : ω A = ν A := by
  obtain ⟨L,hl⟩ := tpCover_exists D
  have cw := tpTilt_central hx hl
  have cv := tpTilt_central hy hl
  have hn : tpScalar β ^ L.card ≠ 0 := pow_ne_zero _ (tpScalar_ne hb)
  obtain ⟨C,hC,he⟩ := tpTilt_test β ho L (tpLocal_one D)
  have hw' := he ω hb hx
  have hv' := he ν hb hy
  rw [hw,mul_one] at hw'
  rw [hv,mul_one] at hv'
  have hne : tpTilt ν β L 1 ≠ 0 := by
    intro h
    exact hn (hv'.symm.trans (tpCentral_zero cv h hC))
  have hsame := tpCentral_unique cw cv hC
  rw [hw',hv'] at hsame
  have hm := mul_left_cancel₀ hn hsame
  obtain ⟨B,hB,he'⟩ := tpTilt_test β ho L hA
  have heq := tpCentral_unique cw cv hB
  rw [← hm,he' ω hb hx,he' ν hb hy] at heq
  exact mul_left_cancel₀ hn (mul_right_cancel₀ hne heq)

theorem tpGlobal_unique (hb : 0 < β) (ho : ∀ N, TpExterior (latticeBox 2 N))
    (hw : ω 1 = 1) (hv : ν 1 = 1) (hx : TpExchange β ω) (hy : TpExchange β ν) : ω = ν := by
  have he : Set.EqOn (⇑ω) (⇑ν) (⋃ n, Set.range ⇑(quasiInclusion 2 4 n)) := by
    intro B hB
    obtain ⟨n,A,rfl⟩ := Set.mem_iUnion.mp hB
    exact tpLocal_unique hb (ho n) hw hv hx hy
      ⟨A,regionToAmbient_box _ quasiInclusion_comp n A⟩
  apply ContinuousLinearMap.ext
  intro A
  exact closure_minimal (t := {B | ω B = ν B}) (fun _ h => he h)
    (isClosed_eq ω.continuous ν.continuous) (quasiInclusion_dense 2 4 A)

end StationaryStates.Common
