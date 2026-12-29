import Statement.Foundations.FiniteTestPrinting.BlockInput
import Statement.Foundations.FiniteTestFormula.PacketData

/-! # Arithmetic numbers for the commutator and clause blocks -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

abbrev TestsOf (p : Inversion) := Index (Fin p.vars) (Fin p.count)
abbrev SignalsOf (p : Inversion) := Primary (Fin p.vars)

def optionNumber {d : ℕ} : Option (Fin d) → ℕ
  | none => 0
  | some j => j.val + 1

def signalNumber {d : ℕ} : Primary (Fin d) → ℕ
  | .inl i => optionNumber i
  | .inr _ => d+1

def ordinal (p : Inversion) : TestsOf p → ℕ
  | .inl (i,j) => optionNumber j + (p.vars+1) * optionNumber i
  | .inr i => (p.vars+1) * (p.vars+1) + optionNumber i

end BoundaryDomains.Bounded
