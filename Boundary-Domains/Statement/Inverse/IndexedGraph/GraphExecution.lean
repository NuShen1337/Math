import Statement.Inverse.Specialize.StaticCommand
import Statement.Inverse.CounterCode.ComputeData
import Statement.Foundations.Oracle.JumpData
import Statement.Foundations.Oracle.OracleGraph

/-! # Coding the input graph at each position of a partial program -/

namespace BoundaryDomains.Counter

open Effective

/-- On each input the program stops and returns the vertex count and edge mask
in the numbering of finite graphs. There is no running time bound. -/
def Prints (e : ℕ) (L : ℕ → Graph) : Prop :=
  ∀ i, ∃ y, y ∈ execute (Nat.pair e i) ∧ read y = L i

def pending (x : Args 2) : ℕ :=
  if (finiteRun x.tail.head x.head).isSome then 0 else 1

def resume (x : ℕ) := (x-1).unpair.1.unpair.2+1

def graphAt (x : ℕ) : Graph :=
  read ((finiteRun x.unpair.1 x.unpair.2).getD 0)

end BoundaryDomains.Counter
