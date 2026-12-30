import StationaryStates.Common.OrbitInput

/-! Embed a trajectory in a common complete C* algebra. The zero used before
the input support fits has no effect on any of the limits. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    {T : FiniteSystem d q} (hc : OrbitCauchy T)
    {r : ℕ}

def orbitApprox (T : FiniteSystem d q) (A : LocalObs (latticeBox d r) q) (H : ℕ) (t : ℝ) : E :=
  if hr : r ≤ H then ι H (interiorTrajectory T A H hr t) else 0

def orbitLimit (T : FiniteSystem d q) (A : LocalObs (latticeBox d r) q) (t : ℝ) : E :=
  limUnder atTop (fun H => orbitApprox ι T A H t)

theorem orbitApprox_of_le (A : LocalObs (latticeBox d r) q) {H : ℕ} (hr : r ≤ H) (t : ℝ) :
    orbitApprox ι T A H t = ι H (interiorTrajectory T A H hr t) := dif_pos hr

include hiso hcomp hc

theorem orbitApprox_cauchy (A : LocalObs (latticeBox d r) q) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    UniformCauchySeqOn (orbitApprox ι T A) atTop (Set.Icc 0 t₀) := by
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  obtain ⟨H₀, hr, h⟩ := hc A t₀ ht₀ ε hε
  have hle (H H' : ℕ) (hH : H₀ ≤ H) (hHH : H ≤ H') (t : ℝ) (ht : t ∈ Set.Icc 0 t₀) :
      dist (orbitApprox ι T A H t) (orbitApprox ι T A H' t) < ε := by
    rw [orbitApprox_of_le ι A (hr.trans hH), orbitApprox_of_le ι A ((hr.trans hH).trans hHH),
      dist_eq_norm, ← hcomp hHH, ← map_sub, hiso]
    exact h H H' hH hHH t ht
  refine ⟨H₀, ?_⟩
  intro H hH H' hH' t ht
  rcases le_total H H' with h₁ | h₁
  · exact hle H H' hH h₁ t ht
  · rw [dist_comm]
    exact hle H' H hH' h₁ t ht

theorem orbitLimit_tendsto (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun H => orbitApprox ι T A H t) atTop (𝓝 (orbitLimit ι T A t)) :=
  ((orbitApprox_cauchy ι hiso hcomp hc A ht).cauchySeq
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)).tendsto_limUnder

theorem orbitLimit_uniform (A : LocalObs (latticeBox d r) q) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    TendstoUniformlyOn (orbitApprox ι T A) (orbitLimit ι T A) atTop (Set.Icc 0 t₀) :=
  (orbitApprox_cauchy ι hiso hcomp hc A ht₀).tendstoUniformlyOn_of_tendsto
    (fun _ ht => orbitLimit_tendsto ι hiso hcomp hc A ht.1)

theorem orbitLimit_epsilon (A : LocalObs (latticeBox d r) q) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H : ℕ, ∀ hH : H₀ ≤ H, ∀ t ∈ Set.Icc 0 t₀,
      ‖ι H (interiorTrajectory T A H (hr.trans hH) t) - orbitLimit ι T A t‖ < ε := by
  obtain ⟨H₀, h⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 (orbitLimit_uniform ι hiso hcomp hc A ht₀) ε hε)
  refine ⟨max r H₀, le_max_left _ _, ?_⟩
  intro H hH t ht
  have hb := h H ((le_max_right _ _).trans hH) t ht
  rw [dist_comm, dist_eq_norm, orbitApprox_of_le ι A ((le_max_left _ _).trans hH)] at hb
  exact hb

end StationaryStates.Common
