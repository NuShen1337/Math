import Theoretical.Hierarchy.Field.PrimeModExistentialModel
import Theoretical.Hierarchy.Toda.TodaQuantifierStepModel

namespace NPOracle.PrimeModReadout

open ParityIsolation TodaExistential

abbrev FlatWitness (p slots : Nat) (W : Type) := Transcript slots × (Fin slots → Block p W)

instance flatWitnessFintype (p slots : Nat) (W : Type) [Fintype W] : Fintype (FlatWitness p slots W) :=
  inferInstanceAs (Fintype (Transcript slots × (Fin slots → Block p W)))

def negate {p : Nat} {W : Type} (verify : W → Bool) : FlatWitness p 1 W → Bool :=
  flatVerify (fun _ => verify) (fun replies => !replies 0)

def amplify {p outer : Nat} {Seed W : Type} (verify : Seed → Transcript outer → W → Bool)
    (tapes : AmplifiedSeed Seed outer) (candidate : Transcript outer) : FlatWitness p (2 * rounds outer) W → Bool :=
  flatVerify (fun j => verify (tapes j) candidate) majority

abbrev IsolationWitness (p outer : Nat) (W : Type) := FlatWitness p (Slots outer) (Transcript outer × W)

def twiceIsolate {p outer : Nat} {W : Type} (verify : Transcript outer → W → Bool) (tapes : DoubleTape outer) :
    FlatWitness p 2 (IsolationWitness p outer W) → Bool :=
  flatVerify (fun j => modExistentialVerifier verify (if j.val = 0 then tapes.1 else tapes.2))
    (fun replies => replies 0 || replies 1)

abbrev ExistsWitness (p outer : Nat) (W : Type) :=
  FlatWitness p 2 (IsolationWitness p outer (FlatWitness p (2 * rounds outer) W))

def existsStep {p outer : Nat} {Seed W : Type} (verify : Seed → Transcript outer → W → Bool)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) : ExistsWitness p outer W → Bool :=
  twiceIsolate (amplify verify tape.1) tape.2

def forallStep {p outer : Nat} {Seed W : Type} (verify : Seed → Transcript outer → W → Bool)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) : FlatWitness p 1 (ExistsWitness p outer (FlatWitness p 1 W)) → Bool :=
  negate (existsStep (fun seed x => negate (verify seed x)) tape)

def bitsBound (p slots sourceBits : Nat) : Nat := slots * ((p - 1) * (sourceBits + 1) + 2)

def existsBitsBound (p outer sourceBits : Nat) : Nat :=
  bitsBound p 2 (bitsBound p (Slots outer) (outer + bitsBound p (2 * rounds outer) sourceBits))

end NPOracle.PrimeModReadout
