import Statement.Foundations.Groups.ClockImageData
import Mathlib.Data.Matrix.Composition
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The short period acts on a cyclic subgroup of the field units -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

abbrev Circle (w : Kˣ) := Subgroup.zpowers w

abbrev Blocks (w : Kˣ) := Matrix (Circle w) (Circle w) K

abbrev Positions (w : Kˣ) := (Fin 3 × Fin 2) × Circle w

def turn (w : Kˣ) : Circle w := ⟨w,Subgroup.mem_zpowers w⟩

def tone (w : Kˣ) : Blocks w :=
  diagonal (fun i => i.val.val)

def inverseTone (w : Kˣ) : Blocks w :=
  diagonal (fun i => (i.val⁻¹).val)

def shift {w : Kˣ} (u : Circle w) : Blocks w :=
  Matrix.of fun i j => if i = u*j then 1 else 0

def letters (w : Kˣ) : Fin 5 → Blocks w :=
  ![1,tone w,inverseTone w,shift (turn w),shift (turn w)⁻¹]

def period (p m : ℕ) : ℕ := orderOf (p : ZMod m)

def size (p m : ℕ) : ℕ := p ^ period p m

def phaseOrder (p m : ℕ) : ℕ := (size p m ^ (6*m) - 1)/m

end BoundaryDomains.Phase
