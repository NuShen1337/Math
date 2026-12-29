import Statement.Foundations.ClauseGraph.ShortClauses
import Statement.Foundations.ClauseGraph.CodePositions

/-! # Reading and expanding a single variable-length clause -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open Bounded
open FiniteTest hiding Test
open EtrInput

def paddedBlock (c : ShortClause) : Bits :=
  ((expandClause c).flatMap List.ofFn).flatMap literalWord

def shortEnd (w : Bits) (i : ℕ) : ℕ :=
  let n := unaryAt w i
  let j := afterUnary w i
  if n = 0 then j else if n = 1 then advance w j else if n = 2 then
    advance w (advance w j) else advance w (advance w (advance w j))

def copyLiteral (w : Bits) (i : ℕ) : Bits :=
  slice w i (advance w i - i)

def expandAt (w : Bits) (i : ℕ) : Bits :=
  let n := unaryAt w i
  let j := afterUnary w i
  let x := copyLiteral w j
  let y := copyLiteral w (advance w j)
  let z := copyLiteral w (advance w (advance w j))
  if n = 0 then paddedBlock .empty else if n = 1 then x ++ x ++ x
    else if n = 2 then x ++ y ++ y else x ++ y ++ z

def locateShort (p : List ShortClause) : ℕ → ℕ :=
  start shortWord (unitCode p.length) p

end BoundaryDomains.ThreeCNF
