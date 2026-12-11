import Theoretical.Machines.BitOracle.BitStreamModel
import Theoretical.Machines.Core.IndexedGeneratorModel

namespace NPOracle.BitEmit

abbrev FunctionOnBits := List Bool → List Bool

/-- One finite machine and one length polynomial for all inputs. -/
def Computes (f : FunctionOnBits) : Prop :=
  ∃ G : SATQueryCertificate.Generator, G.generate = f

def indexed (p : Polynomial Nat) (f : FunctionOnBits) (w : List Bool) :=
  (List.range (p.eval w.length)).flatMap fun i => f (ThresholdEncoding.unary i ++ w)

def header (w : List Bool) := ThresholdEncoding.unary w.length ++ w

def keepWhen (b : Bool) : BitStream.Table :=
  ⟨Option Bool, inferInstance, none, fun mode x =>
    match mode with
    | none => (some (x == b), none)
    | some flag => (some flag, if flag then some x else none), fun _ => none⟩

end NPOracle.BitEmit
