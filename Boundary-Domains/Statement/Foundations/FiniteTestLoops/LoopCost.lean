import Statement.Foundations.FiniteTestLoops.LoopCode

/-! # A work charge for every operation and every loop iteration -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

/-- The charge for an arithmetic gate includes scans over its unary arguments.
A loop pays for its bound, every execution of the body, and a cubic allowance
for moving counters and adding their values. For a feedback register, the
machine first evaluates all entries of the bounded transition table. -/
def Code.work (s : Tape) : Code → ℕ
  | .literal n => n+1
  | .length => s.mass+1
  | .slot i => s.mass+i+1
  | .read i => i.work s + s.mass + 1
  | .gate _ a b => (a.work s + b.work s + 1)^3
  | .total n body =>
    (n.work s + s.mass + 1 + ∑ i ∈ Finset.range (n.eval s), body.work (s.push i))^3
  | .carry n m z p =>
    (n.work s + m.work s + z.work s + s.mass + 1 +
      ∑ i ∈ Finset.range (n.eval s), ∑ j ∈ Finset.range (m.eval s+1),
        p.work ((s.push i).push j))^3

def Printer.work (P : Printer) (w : List Bool) :=
  (Code.total P.width P.mark).work (initial w)

end BoundaryDomains.Bounded
