import Statement.Foundations.Oracle.OracleData
import Mathlib.Computability.PartrecCode

/-! # A self-indexed universal interpreter -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Nat.Partrec Denumerable

/-- The first component of the program string is code, the second component
is data. A program can read its entire input, including its own code. -/
def execute (e : ℕ) : Part ℕ := Code.eval (ofNat Code e.unpair.1) e

def finiteRun (e t : ℕ) : Option ℕ := Code.evaln t (ofNat Code e.unpair.1) e

def Halt (e : ℕ) : Prop := (execute e).Dom

def jump : Oracle := flag Halt

def seen (e t : ℕ) : Prop := (finiteRun e t).isSome = true

end BoundaryDomains.Effective
