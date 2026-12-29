import Statement.Foundations.Alternation.Clock

/-! # An equality-test formula with fan-in at most two -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

inductive Circuit (ι : Type*) where
  | const : Bool → Circuit ι
  | input : ι → Circuit ι
  | inv : Circuit ι → Circuit ι
  | both : Circuit ι → Circuit ι → Circuit ι
  | either : Circuit ι → Circuit ι → Circuit ι

variable {ι : Type*}

def Circuit.eval (x : Word ι) : Circuit ι → Bool
  | .const b => b
  | .input i => x i
  | .inv e => !(e.eval x)
  | .both e f => e.eval x && f.eval x
  | .either e f => e.eval x || f.eval x

def Circuit.size : Circuit ι → ℕ
  | .const _ | .input _ => 1
  | .inv e => e.size + 1
  | .both e f | .either e f => e.size + f.size + 1

def literal (y : Word ι) (i : ι) : Circuit ι :=
  if y i then .input i else .inv (.input i)

def equalTo (y : Word ι) (l : List ι) : Circuit ι :=
  l.foldr (fun i c => .both (literal y i) c) (.const true)

def matchesAny (X : SimpleGraph (Fin n)) (l : List (Fin n)) : Circuit (Slot n) :=
  l.foldr (fun i c => .either (equalTo (start X i) univ.toList) c) (.const false)

def recognizer (X : SimpleGraph (Fin n)) : Circuit (Slot n) := matchesAny X univ.toList

end BoundaryDomains.Flips
