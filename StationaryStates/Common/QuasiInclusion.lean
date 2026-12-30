import StationaryStates.Common.QuasiLocal

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q]

def quasiInclusion (d q : ℕ) [NeZero q] (n : ℕ) :
    LocalObs (latticeBox d n) q →⋆ₐ[ℂ] QuasiLocal d q where
  toFun A := tailClass (boxRep A)
  map_zero' := by
    rw [show (0 : QuasiLocal d q) = tailClass 0 from Completion.coe_zero.symm]
    apply (tailClass_eq_iff _ _).mpr
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [boxEval_rep hm, map_zero, map_zero]
  map_one' := by
    rw [show (1 : QuasiLocal d q) = tailClass 1 from (Completion.coe_one _).symm]
    apply (tailClass_eq_iff _ _).mpr
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [boxEval_rep hm, map_one, map_one]
  map_add' A B := by
    change tailClass (boxRep (A+B)) = ↑(boxRep A) + (↑(boxRep B) : Completion (BoxTail d q))
    rw [← Completion.coe_add]
    apply (tailClass_eq_iff _ _).mpr
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [map_add, boxEval_rep hm, boxEval_rep hm, boxEval_rep hm, map_add]
  map_mul' A B := by
    change tailClass (boxRep (A*B)) = ↑(boxRep A) * (↑(boxRep B) : Completion (BoxTail d q))
    rw [← Completion.coe_mul]
    apply (tailClass_eq_iff _ _).mpr
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [map_mul, boxEval_rep hm, boxEval_rep hm, boxEval_rep hm, map_mul]
  map_star' A := by
    rw [← tailClass_star]
    apply (tailClass_eq_iff _ _).mpr
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [map_star, boxEval_rep hm, boxEval_rep hm, map_star]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change tailClass (boxRep (c • (1 : LocalObs (latticeBox d n) q))) = c • (1 : Completion (BoxTail d q))
    rw [← Completion.coe_one (BoxTail d q), ← Completion.coe_smul]
    apply (tailClass_eq_iff _ _).mpr
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [boxEval_rep hm, map_smul, map_smul, map_one, map_one]

theorem quasiInclusion_norm (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    ‖quasiInclusion d q n A‖ = ‖A‖ := tailClass_rep A

theorem quasiInclusion_comp {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q) :
    quasiInclusion d q n (regionEmbed (latticeBox_mono h) q A) = quasiInclusion d q m A := by
  apply (tailClass_eq_iff (boxRep (regionEmbed (latticeBox_mono h) q A)) (boxRep A)).mpr
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [boxEval_rep hk, boxEval_rep (h.trans hk), regionEmbed_trans]

theorem quasiInclusion_dense (d q : ℕ) [NeZero q] :
    Dense (⋃ n : ℕ, Set.range (quasiInclusion d q n)) := by
  have hd : DenseRange (tailClass (d := d) (q := q)) := Completion.denseRange_coe
  apply Dense.mono _ hd
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,A,h⟩ := tailClass_exists x
  exact Set.mem_iUnion.mpr ⟨n,A,h.symm⟩

end StationaryStates.Common
