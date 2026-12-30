import StationaryStates.Common.BalanceInside
import StationaryStates.Common.MixingConclusion
import StationaryStates.Common.UcpLayerOscillation

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    (e : ℕ → ℝ) (c : ℝ)
    {i l n N k : ℕ} {M : ℝ} (hc : SystemCompatible T) (hb : SystemBound T M)
    (h1 : SystemKillsOne T) (hs : SystemSupport T) (hl : quasiSiteLocality T e)
    (he : ∀ j, 0 ≤ e j) (hm : Antitone e) (hp : 0 ≤ c) (hd : 1 ≤ d)
    (ht : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0))
    (hsize : EntropySize β Φ hμ c)

def boxEP (n : ℕ) (x : Fin d → ℤ) :=
  nestedEntropy T β Φ (latticeBox d n) (hμ.density (latticeBox d n)) x

def boxJ (i n : ℕ) : ℝ := ∑ x ∈ latticeBox d i, boxEP T β Φ hμ n x

def boxTest (n : ℕ) :=
  regionToAmbient (quasiInclusion d q) (latticeBox d n) (layerTest β Φ (hμ.density (latticeBox d n)))

def boxResponse (n : ℕ) (x : Fin d → ℤ) : ℝ :=
  (μ (siteLimit (quasiInclusion d q) T x (boxTest β Φ hμ n))).re

include hp hsize in
theorem boxTest_size (h : n ≤ N) :
    realOscillation (boxTest β Φ hμ n) ≤ c * (latticeBox d N).card := by
  have ha := (hsize (latticeBox d n) ⟨_,center_in_ball _ _⟩).2.2
  exact (layer_ambient_oscillation _ _).trans (ha.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (latticeBox_mono h))) hp))

include hc hb in
theorem boxEP_site (hx : x ∈ latticeBox d n) :
    boxEP T β Φ hμ n x = -(μ (quasiSite (quasiInclusion d q) T (latticeBox d n) x (boxTest β Φ hμ n))).re := by
  rw [boxTest,quasiSite_region (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) T hc hb hx (Finset.Subset.refl _),boxEP,nestedEntropy,
    hμ.density_pair]
  rfl

end StationaryStates.Common
