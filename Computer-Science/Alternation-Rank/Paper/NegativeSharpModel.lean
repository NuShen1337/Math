import Theoretical.Machines.BitOracle.BitWriterModel
import Theoretical.Hierarchy.Toda.TodaWitnessModel

namespace NPOracle.NegativeSharp

open BitEmit

structure Output where
  width : List Bool → Nat
  eval : (w : List Bool) → Transcript (width w) → Bool

structure Uniform (D : Output) : Prop where
  width : Counts id D.width
  eval : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
    (x : ∀ z, Transcript (D.width (w z))), Writes s w →
    Writes s (fun z => List.ofFn (x z)) → Tests s (fun z => D.eval (w z) (x z))

def word (D : Output) (w : List Bool) (k : Nat) :=
  D.eval w (binaryTranscript (D.width w) k)

def flips (D : Output) (w : List Bool) := prefixChanges (word D w) (2 ^ D.width w - 1)

def test (D : Output) (w : List Bool) (k : Nat) :=
  decide (k+1 < 2 ^ D.width w) && Bool.xor (word D w k) (word D w (k+1))

end NPOracle.NegativeSharp
