import StationaryStates.Common.IsingValues
import StationaryStates.Common.OrbitProductState

/-! The diagonal algebra, its cylinder coordinates and the local
multiplication operator appearing in the spin-flip generator. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def isingAssign (Y : Finset (Fin 2 → ℤ)) (η : (Fin 2 → ℤ) → Fin 2) : Config Y 2 :=
  fun x => η x.val

def isingCylinder (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) : QuasiLocal 2 2 :=
  regionToAmbient (quasiInclusion 2 2) Y (diagonal f)

def isingDiagonal : Set (QuasiLocal 2 2) :=
  closure {A | ∃ Y f, A = isingCylinder Y f}

def isingGlobalX (x : Fin 2 → ℤ) : QuasiLocal 2 2 :=
  regionToAmbient (quasiInclusion 2 2) {x} (isingCouplings x false)

def isingLocalRate (β κ J : ℝ) (x : Fin 2 → ℤ) : QuasiLocal 2 2 :=
  isingCylinder (latticeBall 1 x) (fun σ => (isingRate β κ (isingDelta J x (isingRead σ)) : ℂ))

variable {X Y : Finset (Fin 2 → ℤ)}

theorem isingAssign_read (σ : Config Y 2) : isingAssign Y (isingRead σ) = σ := by
  funext x
  exact dif_pos x.property

theorem isingRead_assign (η : (Fin 2 → ℤ) → Fin 2) {x : Fin 2 → ℤ} (hx : x ∈ Y) :
    isingRead (isingAssign Y η) x = η x := dif_pos hx

theorem isingDelta_read (J : ℝ) (x : Fin 2 → ℤ) (η : (Fin 2 → ℤ) → Fin 2)
    (h : latticeBall 1 x ⊆ Y) :
    isingDelta J x (isingRead (isingAssign Y η)) = isingDelta J x η := by
  rw [isingDelta, isingRead_assign _ (h (center_in_ball _ _)), isingDelta]
  congr 1
  exact Finset.sum_congr rfl fun y hy =>
    congrArg _ (isingRead_assign _ (h (isingNeighbors_mem.mp hy).ball))

theorem isingCylinder_mem (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    isingCylinder Y f ∈ isingDiagonal := subset_closure ⟨Y, f, rfl⟩

theorem isingCylinder_embed (h : X ⊆ Y) (f : Config X 2 → ℂ) :
    isingCylinder Y (fun σ => f (restrictCfg h σ)) = isingCylinder X f := by
  rw [isingCylinder, ← ising_embed_diagonal, regionToAmbient_comp _ quasiInclusion_comp,
    isingCylinder]

theorem isingCylinder_norm (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    ‖isingCylinder Y f‖ = ‖f‖ := by
  rw [isingCylinder, regionToAmbient_norm _ quasiInclusion_norm (by decide), l2_opNorm_diagonal]

end StationaryStates.Common
