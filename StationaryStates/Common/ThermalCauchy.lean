import StationaryStates.Common.ThermalFinite

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)

theorem thermal_collar (X : Finset (Fin d → ℤ)) (i : ℕ) :
    ∃ D : Finset (Fin d → ℤ), X ⊆ D ∧ ∀ z ∉ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y := by
  refine ⟨X ∪ X.biUnion (latticeBall i), Finset.subset_union_left, ?_⟩
  intro z hz y hy
  exact le_of_not_ge fun h => hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨y,hy,(mem_latticeBall i y z).mpr h⟩))

theorem thermal_exp_small (C u : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ i : ℕ, C * Real.exp (u - i) < ε := by
  have h : Tendsto (fun i : ℕ => Real.exp (-(i:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h' := h.const_mul (C * Real.exp u)
  rw [mul_zero] at h'
  obtain ⟨i,hi⟩ := (h'.eventually (gt_mem_nhds he)).exists
  exact ⟨i, by rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]; exact hi⟩

include hiso hcomp hΦ hq hr hR hs ht

theorem thermal_near (A : LocalObs X q) (t₀ ε : ℝ) (he : 0 < ε) :
    ∃ D : Finset (Fin d → ℤ), ∀ D' : Finset (Fin d → ℤ), D ⊆ D' →
      ∀ t : ℝ, |t| ≤ t₀ →
        dist (thermalFinite ι Φ D' (regionToAmbient ι X A) t)
          (thermalFinite ι Φ D (regionToAmbient ι X A) t) < ε := by
  obtain ⟨i,hi⟩ := thermal_exp_small (2 * Real.exp R * (X.card:ℝ) * ‖A‖)
    (propagationSpeed d R S * t₀) ε he
  obtain ⟨D,hX,hz⟩ := thermal_collar X i
  refine ⟨D, fun D' h t htm => lt_of_le_of_lt (thermalFinite_compare ι hiso hcomp Φ hΦ hq R hr hR S hs ht
    hX h i (fun z hZ => hz z (Finset.mem_sdiff.mp hZ).2) t A) ?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonneg_left htm (propagationSpeed_pos d R S hs).le) _))
    (by positivity)) hi

include hdense in
theorem thermal_cauchy (A : E) (t₀ : ℝ) :
    UniformCauchySeqOn (fun D => thermalFinite ι Φ D A) atTop (Set.Icc (-t₀) t₀) := by
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε he
  have hh : 0 < ε / 4 := by positivity
  obtain ⟨B,hB,hb⟩ := Metric.mem_closure_iff.mp (hdense A) (ε / 4) hh
  obtain ⟨n,B,rfl⟩ := Set.mem_iUnion.mp hB
  rw [← regionToAmbient_box ι hcomp n B] at hb
  obtain ⟨D,hD⟩ := thermal_near ι hiso hcomp Φ hΦ hq R hr hR S hs ht B t₀ _ hh
  refine ⟨D, ?_⟩
  intro Y hY Z hZ t ht'
  let C := regionToAmbient ι _ B
  have hy := hD Y hY t (abs_le.mpr ht')
  have hz := hD Z hZ t (abs_le.mpr ht')
  apply lt_of_le_of_lt (dist_triangle _ (thermalFinite ι Φ Y C t) _)
  rw [thermalFinite_dist ι Φ hΦ, dist_comm (thermalFinite ι Φ Y C t)]
  refine lt_of_le_of_lt (add_le_add (le_refl _) (dist_triangle _ (thermalFinite ι Φ Z C t) _)) ?_
  rw [thermalFinite_dist ι Φ hΦ]
  have hz' := dist_triangle_right (thermalFinite ι Φ Z C t) (thermalFinite ι Φ Y C t)
    (thermalFinite ι Φ D C t)
  unfold C at *
  linarith

end StationaryStates.Common
