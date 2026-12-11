import Theoretical.Machines.BitOracle.BitSkipModel
import Theoretical.Machines.Core.TraceGeneratorModel

namespace NPOracle.BitEmit

/-- A machine is timed on all words. Its specified outputs can be limited to
the input encodings of a family of indices, without requiring a decoder. -/
def Writes {A : Type} (input output : A → List Bool) : Prop :=
  ∃ G : SATQueryCertificate.Generator, ∀ a, G.generate (input a) = output a

abbrev Counts {A : Type} (input : A → List Bool) (f : A → Nat) :=
  Writes input (fun a => List.replicate (f a) true)

abbrev Tests {A : Type} (input : A → List Bool) (f : A → Bool) :=
  Writes input (fun a => [f a])

def firstBit : BitStream.Table :=
  ⟨Option Bool, inferInstance, none, fun s b => (some (s.getD b), none),
    fun s => some (s.getD false)⟩

def allOnes : BitStream.Table :=
  ⟨Unit, inferInstance, (), fun _ _ => ((),some true), fun _ => none⟩

def indexedWord {A : Type} (input : A → List Bool) (v : A × Nat) :=
  ThresholdEncoding.unary v.2 ++ input v.1

end NPOracle.BitEmit
