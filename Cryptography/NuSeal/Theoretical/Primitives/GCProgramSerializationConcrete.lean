import Theoretical.Circuits.GCProgramSerializationMachine
import Theoretical.Recovery.ConcreteKEExtraction

/-!
# Exact connection to the original concrete KE garbling endpoint

The fixed graphs are literally imageOT.firstCircuit and the concrete C_KE
optionCircuit already used by ConcreteKEExtraction. This adds no alternate
code representation to the original endpoint and no circuit-realization premise.
-/
namespace NuSeal.GCProgramSerialization.Concrete
open NandArithmetic GarblingCircuit

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N payloadLength : Nat)
variable {r k fg : Nat} {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)

noncomputable def endpointGenerator :
    Circuit (dataLength (ConcreteKEExtraction.arity g N payloadLength) r k)
      (descriptionLength (ConcreteKEExtraction.arity g N payloadLength) r k 2 fg
        (ConcreteKEExtraction.cap g N payloadLength)) :=
  generator (computedControls (ConcreteKEExtraction.circuit g N payloadLength))
    (dataSeed (ConcreteKEExtraction.arity g N payloadLength) r k)
    imageOT.firstCircuit (ConcreteKEExtraction.circuit g N payloadLength)

/-- Exact bit-for-bit original endpoint syntax on both branches. -/
theorem endpointGenerator_exact (branch : Bool)
    (mask : Bits (ConcreteKEExtraction.arity g N payloadLength))
    (images : Fin (ConcreteKEExtraction.arity g N payloadLength) → Bool → Bits k)
    (tags : Bits (ConcreteKEExtraction.arity g N payloadLength))
    (selected : Fin (ConcreteKEExtraction.arity g N payloadLength) → Bits r)
    (input : Bits (ConcreteKEExtraction.arity g N payloadLength)) :
    (endpointGenerator g N payloadLength imageOT).eval
      (dataBits branch mask images tags selected none input) =
    description (optionCode imageOT.firstCircuit
      (if branch then .image (ConcreteKEExtraction.circuit g N payloadLength) mask images
      else .guard (evaluateOption (ConcreteKEExtraction.circuit g N payloadLength) input) tags selected)) :=
  computedGenerator_exact imageOT.firstCircuit (ConcreteKEExtraction.circuit g N payloadLength)
    branch mask images tags selected none input

noncomputable def endpointMachine : Turing.FinTM2 :=
  NandTM2Framing.circuitMachine (endpointGenerator g N payloadLength imageOT)

/-- Physically executed exact original GC descriptor, on an ordinary data word. -/
noncomputable def endpointOutputs (branch : Bool)
    (mask : Bits (ConcreteKEExtraction.arity g N payloadLength))
    (images : Fin (ConcreteKEExtraction.arity g N payloadLength) → Bool → Bits k)
    (tags : Bits (ConcreteKEExtraction.arity g N payloadLength))
    (selected : Fin (ConcreteKEExtraction.arity g N payloadLength) → Bits r)
    (input : Bits (ConcreteKEExtraction.arity g N payloadLength)) :
    Turing.TM2OutputsInTime (endpointMachine g N payloadLength imageOT)
      (List.ofFn (dataBits branch mask images tags selected none input))
      (some (List.ofFn (description (optionCode imageOT.firstCircuit
        (if branch then .image (ConcreteKEExtraction.circuit g N payloadLength) mask images
        else .guard (evaluateOption (ConcreteKEExtraction.circuit g N payloadLength) input) tags selected)))))
      (NandTM2Framing.totalClock (endpointGenerator g N payloadLength imageOT)) := by
  have h := NandTM2Framing.outputsInExactTime (endpointGenerator g N payloadLength imageOT)
    (dataBits branch mask images tags selected none input)
  rw [endpointGenerator_exact] at h
  exact h

/-- Measured generator gates depend only on public dimensions and graph bounds. -/
theorem endpointGenerator_gates_le :
    (endpointGenerator g N payloadLength imageOT).gates ≤
      serializationBound (ConcreteKEExtraction.arity g N payloadLength) r k fg
        (ConcreteKEExtraction.cap g N payloadLength) :=
  computedGenerator_gates_le imageOT.firstCircuit (ConcreteKEExtraction.circuit g N payloadLength)

end NuSeal.GCProgramSerialization.Concrete
