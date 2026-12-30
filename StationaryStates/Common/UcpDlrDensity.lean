import StationaryStates.Common.UcpDlrKms
import StationaryStates.Common.UcpDlrRepresents

/-! The exchange identity is a finite matrix equation. Since the path
of every diagonal matrix is constant, all marginal densities must be
diagonal even near the boundary of their volumes. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] (R B C : Obs ι)

theorem dlr_trace_exchange :
    (∀ A, (R * (A * C)).trace = (R * (B * A)).trace) ↔ C * R = R * B := by
  have ht (A : Obs ι) : (R * (A * C)).trace = (C * R * A).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  constructor
  · intro h
    exact eq_of_trace_tests fun A => (ht A).symm.trans ((h A).trans
      (congrArg Matrix.trace (Matrix.mul_assoc R B A).symm))
  · intro h A
    rw [ht,h,Matrix.mul_assoc]

variable {β J : ℝ} {ν : QuasiLocal 2 2 →L[ℂ] ℂ} (hν : QuasiState ν)
    {X Y : Finset (Fin 2 → ℤ)}

theorem dlr_matrix_exchange_iff :
    DlrExchange β J ν ↔
    ∀ (X Y : Finset (Fin 2 → ℤ)) (h : DlrCover 1 X Y) (B : LocalObs X 2),
      let C := regionEmbed h.subset 2 B
      dlrOrbit (isingEnergy J Y) C ((β:ℂ)*Complex.I) * (hν.density Y).mat =
        (hν.density Y).mat * C := by
  let I := quasiInclusion 2 2
  constructor
  · intro he X Y h B C
    apply (dlr_trace_exchange _ _ _).mp
    intro A
    rw [hν.density_pair,hν.density_pair,map_mul (regionToAmbient I Y),map_mul (regionToAmbient I Y)]
    unfold C
    rw [regionToAmbient_comp I quasiInclusion_comp]
    exact he X Y h B A
  · intro he X Y h B A
    have ht := (dlr_trace_exchange _ _ _).mpr (he X Y h B) A
    rw [hν.density_pair,hν.density_pair,map_mul (regionToAmbient I Y),map_mul (regionToAmbient I Y),
      regionToAmbient_comp I quasiInclusion_comp] at ht
    exact ht

theorem dlrPath_diagonal (J : ℝ) (h : DlrCover 1 X Y) (f : Config X 2 → ℂ) (z : ℂ) :
    dlrPath J h (diagonal f) z = regionToAmbient (quasiInclusion 2 2) X (diagonal f) := by
  rw [dlrPath,ising_embed_diagonal,dlrOrbit_diagonal,← ising_embed_diagonal,
    regionToAmbient_comp _ quasiInclusion_comp]

theorem DlrExchange.central (he : DlrExchange β J ν) (X : Finset (Fin 2 → ℤ))
    (f : Config X 2 → ℂ) :
    diagonal f * (hν.density X).mat = (hν.density X).mat * diagonal f := by
  obtain ⟨Y,h,_⟩ := dlr_cover_exists 1 X ∅
  apply (dlr_trace_exchange _ _ _).mp
  intro A
  have ht := he X Y h (diagonal f) (regionEmbed h.subset 2 A)
  rw [dlrPath_diagonal,regionToAmbient_comp _ quasiInclusion_comp] at ht
  rw [hν.density_pair,hν.density_pair,map_mul (regionToAmbient (quasiInclusion 2 2) X),map_mul (regionToAmbient (quasiInclusion 2 2) X)]
  exact ht

theorem DlrExchange.represents (he : DlrExchange β J ν) : DlrRepresents (dlrLawOf hν) ν := by
  apply (dlrRepresents_iff hν).mpr
  intro X
  ext σ τ : 2
  by_cases h : σ = τ
  · subst τ
    rw [dlrDiagonal,diagonal_apply_eq,dlrLawOf_diag]
  rw [dlrDiagonal,diagonal_apply_ne _ h]
  have hm := congrArg (fun A : LocalObs X 2 => A σ τ)
    (he.central hν X (fun ξ => if σ = ξ then 1 else 0))
  simpa only [diagonal_mul,mul_diagonal,if_pos rfl, if_true,if_neg h,one_mul,mul_zero] using hm

end StationaryStates.Common
