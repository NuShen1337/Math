import Statement
import Mathlib.Data.Fin.Tuple.Basic

namespace NPOracle

namespace FinalOutput

variable {n : Nat}

def graph (G : SignedDAG n) : SignedDAG (n + 1) where
  pos := fun i => Fin.lastCases (fun _ => True) (fun j => G.pos j) i
  neg := fun i => Fin.lastCases (fun _ => True) (fun j => G.neg j) i

def actual (g : Transcript n → Bool) : System (n + 1) :=
  fun i => Fin.lastCases (fun p => g p = true) (fun _ _ => True) i

def out (v : Transcript (n + 1)) : Bool := v (Fin.last n)

def priorBits (v : Transcript (n + 1)) : Transcript n := Fin.init v

def append (v : Transcript n) (b : Bool) : Transcript (n + 1) := Fin.snoc v b

def ones (n : Nat) : Transcript n := fun _ => true

end FinalOutput

end NPOracle
