import Statement.Inverse.Shortening.EquationData

/-! # One word occurrence for every unit of cleared coefficient -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

abbrev Copy (f : Expr V) :=
  Σ i : Fin (Short.expand f).length, Fin (Short.multiplicity (Short.terms f) i)

def letters {f : Expr V} (c : Copy f) : Short.Wrd V := (Short.terms f c.1).2

def minus {f : Expr V} (c : Copy f) : Bool := decide (Short.integer (Short.terms f) c.1 < 0)

/-- The extra position at the end is an identity step. This gives even the
empty word its own terminal coordinate. -/
abbrev Step (L : J → Expr V) :=
  Σ j : J, Σ c : Copy (L j), Fin ((letters c).length+1)

abbrev Place (L : J → Expr V) := Option (Step L)

def final (L : J → Expr V) (j : J) (c : Copy (L j)) : Step L := ⟨j,c,0⟩

def parent (t : Step L) : Place L :=
  if h : t.2.2.val < (letters t.2.1).length then
    some ⟨t.1,t.2.1,⟨t.2.2.val+1,Nat.succ_lt_succ h⟩⟩
  else none

def item (t : Step L) := (letters t.2.1)[t.2.2.val]?

def flip (t : Step L) : Bool := ((item t).map Prod.snd).getD false

def signal (t : Step L) : Option V := (item t).map Prod.fst

def fromPlace (t : Step L) : Place L := if flip t then some t else parent t

def toPlace (t : Step L) : Place L := if flip t then parent t else some t

end BoundaryDomains.Common
