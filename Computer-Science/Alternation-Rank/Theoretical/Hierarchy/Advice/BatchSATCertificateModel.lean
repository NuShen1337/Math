import Theoretical.Machines.Core.FixedBatchAdviceModel
import Theoretical.Machines.Circuits.BooleanCircuitModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace NPOracle.BatchAdvice

noncomputable def circuitSATBit {w : Nat} (C : BooleanCircuit w) : Bool :=
  @decide (∃ assignment : Fin w → Bool, C.eval assignment = true) (Classical.propDecidable _)

def countBits {n : Nat} (b : Fin n → Bool) : Nat :=
  (List.ofFn (fun i => if b i then (1 : Nat) else 0)).sum

/-- The certificate carries a selection bit for each occurrence and a
satisfying assignment for every selected occurrence. Its remaining fields
are irrelevant. -/
def checkSATCertificates {w t q : Nat} (queries : Fin t → Fin q → BooleanCircuit w)
    (out : Fin t → (Fin q → Bool) → Bool) (threshold : Nat) (guess : Bool)
    (mask : Fin t → Fin q → Bool) (assignments : Fin t → Fin q → Fin w → Bool) : Bool :=
  let slots : Fin (t * q) → Fin t × Fin q := finProdFinEquiv.symm
  let verified := (List.ofFn (fun slot =>
    let (i, j) := slots slot
    !mask i j || (queries i j).eval (assignments i j))).all id
  verified && decide (threshold ≤ countBits (fun slot => mask (slots slot).1 (slots slot).2)) &&
    decide (t < 2 * countBits (fun i => out i (mask i) == guess))

end NPOracle.BatchAdvice
