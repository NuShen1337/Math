import Statement.Foundations.FiniteTestCompiler.TrialNumbers

/-! # How the three clause tags and the pair of commutation ports read their variables -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

open Template
variable {d : ℕ} {p : A → Inversion}

def fromClause (d : ℕ) (t : Packet) : Port → ℕ
  | .unit => if t.kind = 0 then t.first+1 else 0
  | .augend => if t.kind = 1 then t.first+1 else 0
  | .addend => if t.kind = 1 then t.second+1 else 0
  | .total => if t.kind = 1 then t.third+1 else d+1
  | .input => if t.kind = 2 then t.first+1 else 0
  | .inverse => if t.kind = 2 then t.second+1 else 0
  | _ => 0

def fromPair (d i : ℕ) : Port → ℕ
  | .left => i / (d+1)
  | .right => i % (d+1)
  | .total => d+1
  | _ => 0

def fromIdle (d : ℕ) : Port → ℕ
  | .total => d+1
  | _ => 0

def valueAt (p : Inversion) (i : ℕ) (a : Port) : ℕ :=
  let b := (p.vars+1)*(p.vars+1)
  if i < b then fromPair p.vars i a else
  if i = b then fromIdle p.vars a else
  fromClause p.vars (rowData p (i-b-1)) a

end BoundaryDomains.Bounded
