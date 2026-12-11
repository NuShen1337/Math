import Theoretical.Circuits.GarblingCircuitOption

/-! # Explicit NAND presentation of the image OT primitive

The actual first-message circuit is data. The only semantic premise in this
primitive interface is the already accepted perfect OT functionality. There
is no free equation identifying an arbitrary first-message oracle with a DAG.
-/
namespace NuSeal

structure CircuitOT (r k fg : Nat) (SenderTape Response : Type*) where
  firstCircuit : GarblingCircuit.Bounded (1+r) k fg
  send : (Fin k → Bool) → (Bool → Bool) → SenderTape → Response
  decode : Bool → (Fin r → Bool) → Response → Bool
  correct : ∀ choice receiver payload sender,
    decode choice receiver
      (send (GarblingCircuit.first firstCircuit choice receiver) payload sender) = payload choice

def CircuitOT.toOT {r k fg : Nat} {ST Response : Type*}
    (ot : CircuitOT r k fg ST Response) : TwoMessageOT (Fin r → Bool) ST (Fin k → Bool) Response where
  first := GarblingCircuit.first ot.firstCircuit
  send := ot.send
  decode := ot.decode
  correct := ot.correct

@[simp] theorem CircuitOT.toOT_first {r k fg : Nat} {ST Response : Type*}
    (ot : CircuitOT r k fg ST Response) : ot.toOT.first = GarblingCircuit.first ot.firstCircuit := rfl

end NuSeal
