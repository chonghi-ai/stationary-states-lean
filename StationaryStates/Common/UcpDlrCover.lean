import StationaryStates.Common.NestedEnergy
import StationaryStates.Common.KmsEntireDense
import StationaryStates.Common.IncidentEvolution

/-! Real-time stabilization in a region containing all interactions which
meet the tested support. This is used for the local DLR equations. -/
noncomputable section
namespace StationaryStates.Common
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator
variable {d q : ℕ} {X Y W : Finset (Fin d → ℤ)} {R : ℕ}

def DlrCover (R : ℕ) (X Y : Finset (Fin d → ℤ)) : Prop :=
  ∀ x ∈ X, latticeBall R x ⊆ Y

theorem DlrCover.subset (h : DlrCover R X Y) : X ⊆ Y :=
  fun x hx => h x hx (center_in_ball _ _)

theorem dlr_cover_exists (R : ℕ) (X W : Finset (Fin d → ℤ)) :
    ∃ Y, DlrCover R X Y ∧ W ⊆ Y := by
  refine ⟨W ∪ X.biUnion (latticeBall R),?_,Finset.subset_union_left⟩
  exact fun x hx _ hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)

variable (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hr : InteractionRange Φ R) (hc : InteractionCommutes Φ)

include hr in
theorem dlr_remote_commute (h : DlrCover R X Y) (g : Y ⊆ W) (A : LocalObs X q) :
    Commute (nestedEnergy Φ g) (regionEmbed (h.subset.trans g) q A) := by
  rw [nestedEnergy_sum]
  refine Commute.sum_left _ _ _ fun Z hz => ?_
  obtain ⟨hW,hY⟩ := Finset.mem_sdiff.mp hz
  rw [ambientInteraction,dif_pos (Finset.mem_powerset.mp hW)]
  by_cases h0 : Φ Z = 0
  · rw [h0,map_zero]; exact Commute.zero_left _
  apply regionEmbed_commute
  refine Finset.disjoint_left.mpr fun x hx hx' => hY (Finset.mem_powerset.mpr ?_)
  exact fun z hz => h x hx' ((mem_latticeBall _ _ _).mpr (hr Z h0 x hx z hz))

include hc in
theorem dlr_energy_commute (g : Y ⊆ W) :
    Commute (regionEmbed g q (boxHamiltonian Y q Φ)) (nestedEnergy Φ g) := by
  rw [nested_embed_sum,nestedEnergy_sum]
  refine Commute.sum_left _ _ _ fun Z hz => Commute.sum_right _ _ _ fun U hu => ?_
  rw [ambientInteraction,ambientInteraction,dif_pos ((Finset.mem_powerset.mp hz).trans g),
    dif_pos (Finset.mem_powerset.mp (Finset.mem_sdiff.mp hu).1)]
  exact hc _ _ _ _ _

include hr hc in
theorem dlr_evolution (h : DlrCover R X Y) (g : Y ⊆ W) (A : LocalObs X q) (t : ℝ) :
    boxEvolution (boxHamiltonian W q Φ) t (regionEmbed (h.subset.trans g) q A) =
      regionEmbed g q (boxEvolution (boxHamiltonian Y q Φ) t (regionEmbed h.subset q A)) := by
  have he := boxEvolution_drop_commuting (dlr_energy_commute Φ hc g)
    (dlr_remote_commute Φ hr h g A) t
  rw [nestedEnergy,add_sub_cancel] at he
  rw [regionEmbed_evolution,regionEmbed_trans]
  exact he

include hr hc in
theorem dlr_thermal [NeZero q] (h : DlrCover R X Y) (A : LocalObs X q) (t : ℝ) :
    let I := quasiInclusion d q
    thermalLimit I Φ (regionToAmbient I X A) t =
      regionToAmbient I Y (boxEvolution (boxHamiltonian Y q Φ) t (regionEmbed h.subset q A)) := by
  intro I
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop Y] with W g
  rw [thermalFinite_local I quasiInclusion_comp Φ (h.subset.trans g),
    dlr_evolution Φ hr hc h g,regionToAmbient_comp I quasiInclusion_comp]

end StationaryStates.Common
