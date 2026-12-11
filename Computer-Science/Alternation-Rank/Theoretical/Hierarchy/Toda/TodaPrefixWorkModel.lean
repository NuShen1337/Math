import Theoretical.Hierarchy.Toda.TodaQuantifierPrefixModel
import Theoretical.Machines.Core.StaticParityWorkModel

namespace NPOracle.TodaExistential

open ParityIsolation

def negateWork {n : Nat} (verify : Transcript n → Bool × Nat) : Transcript (StaticParity.arity 1 n) → Bool × Nat :=
  StaticParity.evaluateWork (fun _ => verify) (fun bit => !bit 0)

def amplifyWork {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (tapes : AmplifiedSeed Seed outer) (candidate : Transcript outer) :
    Transcript (StaticParity.arity (2 * rounds outer) leaf) → Bool × Nat :=
  StaticParity.evaluateWork (fun j => verify (tapes j) candidate) majority

def isolateWork {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool × Nat) (tape : BatchTape outer) :
    Transcript (StaticParity.arity (Slots outer) (outer + leaf)) → Bool × Nat :=
  StaticParity.evaluateWork (fun i bits =>
    let (j, k) := (finProdFinEquiv (m := 9) (n := outer + 3)).symm i
    let (x, w) := splitWitness (outer := outer) (leaf := leaf) bits
    if hashValue (tape j k) (assignmentVector x) = 0 then verify x w else (false, 0))
    (fun replies => (List.ofFn replies).any id)

def existentialWork {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) : Transcript (nextWidth outer leaf) → Bool × Nat :=
  StaticParity.evaluateWork
    (fun j => isolateWork (amplifyWork verify tape.1) (if j.val = 0 then tape.2.1 else tape.2.2))
    (fun replies => replies 0 || replies 1)

def universalWork {Seed : Type} {outer leaf : Nat} (verify : Seed → Transcript outer → Transcript leaf → Bool × Nat)
    (tape : AmplifiedSeed Seed outer × DoubleTape outer) : Transcript (universalWidth outer leaf) → Bool × Nat :=
  negateWork (existentialWork (fun seed x => negateWork (verify seed x)) tape)

namespace Quantifiers

def compileWork : (qs : Quantifiers) → (Assignments qs → Bool) → Seed qs → Transcript (witnessWidth qs) → Bool × Nat
  | .done, body, _, _ => (body (), 1)
  | .existsBits _ rest, body, tape, witness =>
    existentialWork (fun innerTape x => compileWork rest (fun ys => body (x, ys)) innerTape) tape witness
  | .forallBits _ rest, body, tape, witness =>
    universalWork (fun innerTape x => compileWork rest (fun ys => body (x, ys)) innerTape) tape witness

def callsBound : Quantifiers → Nat
  | .done => 1
  | .existsBits n rest | .forallBits n rest => 2 * Slots n * (2 * rounds n) * callsBound rest

end Quantifiers

end NPOracle.TodaExistential
