import Theoretical.Hierarchy.Field.PrimeModQuantifierStepModel
import Theoretical.Hierarchy.Toda.TodaPrefixCoinsModel

namespace NPOracle.PrimeModReadout

open TodaExistential Quantifiers

def PrefixWitness (p : Nat) : Quantifiers → Type
  | .done => Unit
  | .existsBits n rest => ExistsWitness p n (PrefixWitness p rest)
  | .forallBits n rest => FlatWitness p 1 (ExistsWitness p n (FlatWitness p 1 (PrefixWitness p rest)))

instance prefixWitnessFintype (p : Nat) : (qs : Quantifiers) → Fintype (PrefixWitness p qs)
  | .done => inferInstanceAs (Fintype Unit)
  | .existsBits n rest =>
    letI := prefixWitnessFintype p rest
    inferInstanceAs (Fintype (ExistsWitness p n (PrefixWitness p rest)))
  | .forallBits n rest =>
    letI := prefixWitnessFintype p rest
    inferInstanceAs (Fintype (FlatWitness p 1 (ExistsWitness p n (FlatWitness p 1 (PrefixWitness p rest)))))

def prefixVerifier (p : Nat) : (qs : Quantifiers) → (Assignments qs → Bool) → Seed qs → PrefixWitness p qs → Bool
  | .done, body, _, _ => body ()
  | .existsBits _ rest, body, tape, witness =>
    existsStep (p := p) (fun innerTape x => prefixVerifier p rest (fun ys => body (x, ys)) innerTape) tape witness
  | .forallBits _ rest, body, tape, witness =>
    forallStep (p := p) (fun innerTape x => prefixVerifier p rest (fun ys => body (x, ys)) innerTape) tape witness

def prefixBits (p : Nat) : Quantifiers → Nat
  | .done => 0
  | .existsBits n rest => existsBitsBound p n (prefixBits p rest)
  | .forallBits n rest => bitsBound p 1 (existsBitsBound p n (bitsBound p 1 (prefixBits p rest)))

end NPOracle.PrimeModReadout
