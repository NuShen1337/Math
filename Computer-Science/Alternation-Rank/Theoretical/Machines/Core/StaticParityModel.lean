import Theoretical.Hierarchy.Advice.AdaptiveParityBitsModel
import Mathlib.Algebra.BigOperators.Fin

namespace NPOracle.StaticParity

open AdaptiveParityFlatten

def arity (q width : Nat) : Nat := q + q * (width + 1)

def positionEquiv (q width : Nat) : BitPosition (fun _ : Fin q => width) ≃ Fin (arity q width) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaEquivProdOfEquiv fun _ : Fin q => (finSuccEquiv width).symm).trans
    finProdFinEquiv)).trans finSumFinEquiv

def program {q width : Nat} (verify : Fin q → Transcript width → Bool) (output : Transcript q → Bool) :
    Program q (fun _ => width) where
  accepts i _ w := verify i w
  output := output

/-- Use one canonical Boolean witness, with `q * (width + 2)` bit positions,
to implement any Boolean readout of `q` separate parity computations. -/
def verifier {q width : Nat} (verify : Fin q → Transcript width → Bool) (output : Transcript q → Bool)
    (witness : Transcript (arity q width)) : Bool :=
  checkBits (program verify output) (fun pos => witness (positionEquiv q width pos))

noncomputable def parity {width : Nat} (verify : Transcript width → Bool) : Bool :=
  eventCount (Transcript width) (fun witness => verify witness = true) % 2 == 1

end NPOracle.StaticParity
