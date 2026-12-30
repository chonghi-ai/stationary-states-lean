import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}

def entropyP (β s t : ℝ) : ℝ :=
  (2/β) * (cos (π*s) * cosh (2*π*t/β)) / (cosh (4*π*t/β) + cos (2*π*s))

def entropyQ (β s u : ℝ) : ℝ :=
  ∫ t, (gaussianKernel (u-t)).re * entropyP β s t

def entropySymbol (β s ν : ℝ) : ℝ :=
  wHat ν * (cosh (β*s*ν/2) / (2*cosh (β*ν/4)))

theorem entropySymbol_zero (β ν : ℝ) :
    entropySymbol β 0 ν = wHat ν / (2*cosh (β*ν/4)) := by
  simp [entropySymbol, div_eq_mul_inv]

theorem entropySymbol_shift (β s ν : ℝ) :
    entropySymbol β s ν = entropySymbol β 0 ν * cosh (β*s*ν/2) := by
  rw [entropySymbol_zero,entropySymbol]
  ring

end StationaryStates.Common
