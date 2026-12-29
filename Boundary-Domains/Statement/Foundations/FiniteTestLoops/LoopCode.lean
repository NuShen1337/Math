import Statement.Foundations.FiniteTestLoops.LoopInput

/-! # Bounded sums with a fresh counter for the loop body -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

def iterate (m z : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => min m z
  | i+1 => min m (step i (iterate m z step i))

/-- The accumulator of a sum cannot affect the next summand. A feedback
register can be read by the next iteration, subject to a fixed bound. -/
inductive Code where
  | literal (n : ℕ)
  | length
  | slot (j : ℕ)
  | read (i : Code)
  | gate (op : Op) (a b : Code)
  | total (bound body : Code)
  | carry (bound cap seed step : Code)

def Code.eval (s : Tape) : Code → ℕ
  | .literal n => n
  | .length => s.word.length
  | .slot i => s.atSlot i
  | .read i => (s.atBit (i.eval s)).toNat
  | .gate op a b => op.apply (a.eval s) (b.eval s)
  | .total n body => ∑ i ∈ Finset.range (n.eval s), body.eval (s.push i)
  | .carry n m z p => iterate (m.eval s) (z.eval s)
      (fun i j => p.eval ((s.push i).push j)) (n.eval s)

structure Printer where
  width : Code
  mark : Code

def Printer.run (P : Printer) (w : List Bool) : List Bool :=
  List.ofFn fun i : Fin (P.width.eval (initial w)) =>
    decide (P.mark.eval ((initial w).push i.val) ≠ 0)

end BoundaryDomains.Bounded
