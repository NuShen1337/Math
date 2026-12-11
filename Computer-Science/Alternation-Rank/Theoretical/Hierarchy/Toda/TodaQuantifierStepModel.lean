import Theoretical.Hierarchy.Toda.TodaRandomExistentialModel
import Theoretical.Machines.Core.StaticParityModel

namespace NPOracle.TodaExistential

open ParityIsolation

def rounds (outer : Nat) : Nat := 8 * (outer + 4)

abbrev AmplifiedSeed (Seed : Type) (outer : Nat) := Fin (2 * rounds outer) → Seed

def majority {r : Nat} (answers : Transcript (2 * r)) : Bool :=
  decide (r < ∑ i, if answers i then 1 else 0)

def amplified {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool)
    (tapes : AmplifiedSeed Seed outer) (candidate : Transcript outer) :
    Transcript (StaticParity.arity (2 * rounds outer) leaf) → Bool :=
  StaticParity.verifier (fun j => verify (tapes j) candidate) majority

def existentialVerifier {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool) (tape : BatchTape outer) :
    Transcript (StaticParity.arity (Slots outer) (outer + leaf)) → Bool :=
  StaticParity.verifier (fun i => (existentialProgram verify tape).accepts i (AdaptiveParityFlatten.zeros _))
    (fun replies => (List.ofFn replies).any id)

def twoIsolationVerifier {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (tapes : DoubleTape outer) : Transcript (StaticParity.arity 2 (StaticParity.arity (Slots outer) (outer + leaf))) → Bool :=
  StaticParity.verifier (fun j => existentialVerifier verify (if j.val = 0 then tapes.1 else tapes.2))
    (fun replies => replies 0 || replies 1)

def nextWidth (outer leaf : Nat) : Nat :=
  StaticParity.arity 2 (StaticParity.arity (Slots outer) (outer + StaticParity.arity (2 * rounds outer) leaf))

def existentialStep {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) : Transcript (nextWidth outer leaf) → Bool :=
  twoIsolationVerifier (amplified verify tape.1) tape.2

end NPOracle.TodaExistential
