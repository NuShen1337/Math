import Statement.Inverse.SignRepair.SignData

/-! # Two anticommuting involutions per independent bit -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

def partner (i j : V × Bool) : Bool := decide (i.1 = j.1 ∧ i.2 ≠ j.2)

abbrev Bits (V : Type) := V → Bool

def toggle (i : V) (x : Bits V) : Bits V := fun j => if i = j then !(x j) else x j

variable [Fintype V]

abbrev size (V : Type) [Fintype V] := Fintype.card (Bits V)

def bit (i : V) (x : Fin (size V)) : Bool := (Fintype.equivFin (Bits V)).symm x i

def change (i : V) (x : Fin (size V)) : Fin (size V) :=
  Fintype.equivFin (Bits V) (toggle i ((Fintype.equivFin (Bits V)).symm x))

def diag (i : V) : Square (size V) := diagonal fun x => phase (bit i x)

def move (i : V) : Square (size V) :=
  Matrix.of fun x y => if change i x = y then 1 else 0

def generators (p : V × Bool) : Square (size V) := if p.2 then move p.1 else diag p.1

end BoundaryDomains.Pauli
