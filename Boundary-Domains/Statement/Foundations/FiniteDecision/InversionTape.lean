import Statement.Foundations.FiniteDecision.InversionData
import Statement.Foundations.FiniteTestSteps.IntegerBlockCode

/-! # A total numbering for bounded inversion systems -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev Tape := ℕ × ℕ × ℕ

def clauseNumber : Clause (Fin n) → ℕ
  | .one i => Nat.pair 0 i.val
  | .plus i j k => Nat.pair 1 (Nat.pair i.val (Nat.pair j.val k.val))
  | .inv i j => Nat.pair 2 (Nat.pair i.val j.val)

def slotAt (h : 0 < n) (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ h⟩

def unpackClause (h : 0 < n) (i : ℕ) : Clause (Fin n) :=
  let t := i.unpair.2
  if i.unpair.1 = 0 then .one (slotAt h t)
  else if i.unpair.1 = 1 then
    .plus (slotAt h t.unpair.1) (slotAt h t.unpair.2.unpair.1) (slotAt h t.unpair.2.unpair.2)
  else .inv (slotAt h t.unpair.1) (slotAt h t.unpair.2)

def readTape (a : Tape) : Inversion :=
  if h : 0 < a.1 then
    ⟨a.1,a.2.1,fun i => unpackClause h (item a.2.2 i.val)⟩
  else ⟨a.1,0,Fin.elim0⟩

def normalizeClause (n i : ℕ) : ℕ :=
  let t := i.unpair.2
  if i.unpair.1 = 0 then Nat.pair 0 (t%n)
  else if i.unpair.1 = 1 then
    Nat.pair 1 (Nat.pair (t.unpair.1%n) (Nat.pair (t.unpair.2.unpair.1%n) (t.unpair.2.unpair.2%n)))
  else Nat.pair 2 (Nat.pair (t.unpair.1%n) (t.unpair.2%n))

def readNumber (p : Inversion) (j : ℕ) :=
  if h : j < p.count then clauseNumber (p.clause ⟨j,h⟩) else 0

end BoundaryDomains.FiniteTest
