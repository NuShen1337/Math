import Statement

namespace NPOracle.CompressionGap

/-- The control query always rejects. Off the certified slice, each data
query is the NOR of its earlier data bits. -/
def uncompressed (d : Nat) : System (d + 1) :=
  fun i h => ∃ hi : 0 < i.val, h ⟨0, hi⟩ = false ∨
    ∀ j, 0 < j.val → h j = false

def reduced (d : Nat) : System (d + 1) := fun i _ => 0 < i.val

def fullGraph (d : Nat) : SignedDAG (d + 1) where
  pos := fun _ _ => False
  neg := fun i _ => 1 < i.val

def emptyGraph (d : Nat) : SignedDAG (d + 1) where
  pos := fun _ _ => False
  neg := fun _ _ => False

def lastBit (d : Nat) (x : Transcript (d + 2)) : Bool := x (Fin.last (d + 1))

end NPOracle.CompressionGap
