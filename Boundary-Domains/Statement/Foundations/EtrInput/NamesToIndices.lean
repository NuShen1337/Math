import Statement.Foundations.EtrInput.BinaryClauses

/-! # Densely numbering each name by its first occurrence -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

def address (p : Rows) (k : Bits) : Fin (3*p.length+1) :=
  if h : ∃ j < 3*p.length, slot p j = k then
    ⟨Nat.find h, Nat.lt_succ_of_lt (Nat.find_spec h).1⟩
  else ⟨3*p.length,Nat.lt_succ_self _⟩

def rename (p : Rows) : Row → Clause (Fin (3*p.length+1))
  | .one x => .one (address p x)
  | .plus x y z => .plus (address p x) (address p y) (address p z)
  | .inv x y => .inv (address p x) (address p y)

def compact (p : Rows) : Inversion :=
  ⟨3*p.length+1,p.length,fun i => rename p (p.get i)⟩

end BoundaryDomains.EtrInput
