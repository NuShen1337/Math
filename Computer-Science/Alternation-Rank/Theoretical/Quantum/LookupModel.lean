import Theoretical.Quantum.CoherentModel
import Statement

namespace NPOracle

variable {Addr Work : Type} {k q : Nat}

abbrev LookupBasis (Addr Work : Type) (k q : Nat) :=
  BatchBasis Addr ((Fin k → Transcript q) × Work) k

def lookupLoad (key : Addr → Transcript q)
    (b : LookupBasis Addr Work k q) : LookupBasis Addr Work k q :=
  (b.1, b.2.1, fun i j => Bool.xor (b.2.2.1 i j) (key (b.1 i) j), b.2.2.2)

def lookupFlip (f : Transcript q → Bool) (b : LookupBasis Addr Work k q) :
    LookupBasis Addr Work k q :=
  (b.1, fun i => Bool.xor (b.2.1 i) (f (b.2.2.1 i)), b.2.2)

def lookupInput (b : BatchBasis Addr Work k) : LookupBasis Addr Work k q :=
  (b.1, b.2.1, fun _ => zeroTranscript q, b.2.2)

def discardScratch (b : LookupBasis Addr Work k q) : BatchBasis Addr Work k :=
  (b.1, b.2.1, b.2.2.2)

/-- Attach zeroed scratch registers while preserving arbitrary superpositions
and entanglement in the original registers. -/
noncomputable def withScratch (x : EuclideanSpace ℂ (BatchBasis Addr Work k)) :
    EuclideanSpace ℂ (LookupBasis Addr Work k q) := by
  classical
  exact WithLp.toLp 2 fun b => if b.2.2.1 = (fun _ => zeroTranscript q)
    then x (discardScratch b) else 0

end NPOracle
