import Statement.Foundations.ClauseGraph.OccurrenceCode

/-! # A clause of width at most three, including the empty clause -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest

inductive ShortClause where
  | empty
  | one (x : Literal)
  | pair (x y : Literal)
  | three (x y z : Literal)

def literals : ShortClause → List Literal
  | .empty => []
  | .one x => [x]
  | .pair x y => [x,y]
  | .three x y z => [x,y,z]

def shortSAT (p : List ShortClause) : Prop :=
  ∃ a : List Bool → Bool, ∀ c ∈ p, ∃ x ∈ literals c, a x.1 = x.2

abbrev Triple := Fin 3 → Literal

def triple (x y z : Literal) : Triple :=
  fun j => if j.val = 0 then x else if j.val = 1 then y else z

def expandClause : ShortClause → List Triple
  | .empty => [fun _ => ([],true),fun _ => ([],false)]
  | .one x => [triple x x x]
  | .pair x y => [triple x y y]
  | .three x y z => [triple x y z]

def fromTriples (l : List Triple) : Formula where
  rows := l.length
  entry i := let d := finProdFinEquiv.symm i
             l.get d.1 d.2

def pad (p : List ShortClause) := fromTriples (p.flatMap expandClause)

def shortWord (c : ShortClause) : List Bool :=
  unitCode (literals c).length ++ (literals c).flatMap literalWord

def shortCode (p : List ShortClause) : List Bool :=
  unitCode p.length ++ p.flatMap shortWord

def shortProblem : Problem := ⟨List ShortClause,shortCode,shortSAT⟩

end BoundaryDomains.ThreeCNF
