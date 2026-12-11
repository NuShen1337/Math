import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalQuery
import Theoretical.Transfer.Encoded.EncodedCommonOracleQueryResources
import Theoretical.Transfer.Encoded.EncodedCommonOracleSampleCosts
import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessingResources

/-! # Uniform physical resource envelope for every original baseline/probe
The only numerical hypotheses bound the original evaluator graph and actual
primitive/description bit widths. Payload sampling, encryption, control, and
all query sites are the constructed syntax. No whole-query efficiency premise
or arbitrary finite-kernel realizability claim occurs here. -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.EncodedCommonOracle.Original.Resources
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open InnerMatrixScheme
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- Fixed polynomial expression for the physical query's stored wires. -/
def queryWireBudget (L menu w keyBits known context tape payloadGates encryptionWires : Nat) : Nat :=
  extras keyBits known context+12+2*payloadGates+(L+1)*encryptionWires+
    nandBudget L menu w known 0+2*tape+menu

theorem queryWireBudget_polynomiallyBounded
    (L menu w keyBits known context tape payloadGates encryptionWires : Nat → Nat)
    (hL : PolynomiallyBounded L) (hm : PolynomiallyBounded menu) (hw : PolynomiallyBounded w)
    (hkey : PolynomiallyBounded keyBits) (hknown : PolynomiallyBounded known)
    (hcontext : PolynomiallyBounded context) (htape : PolynomiallyBounded tape)
    (hM : PolynomiallyBounded payloadGates) (hE : PolynomiallyBounded encryptionWires) :
    PolynomiallyBounded (fun N => queryWireBudget (L N) (menu N) (w N) (keyBits N)
      (known N) (context N) (tape N) (payloadGates N) (encryptionWires N)) := by
  unfold queryWireBudget nandBudget extras
  repeat' first | assumption | apply polynomiallyBounded_add | apply polynomiallyBounded_mul |
    exact polynomiallyBounded_const _

attribute [local irreducible] queryController sampleCommonOracle conditionalController

theorem query_oracleWires {σ : Signature} {L menu w keyBits kappa Lw context tape : Nat}
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw context+(1+tape)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (queryController (k := menu) M enc query).program.oracleWires =
      (L+1)*enc.program.oracleWires+2*tape+menu+2 := by
  rw [EncodedKEEncryption.oracleWires_eq_cost,queryController_oracleCost,sampleCommonOracle_oracleCost]
  change enc.program.oracleCost σ.outputArity+
    (2*tape+menu+L*enc.program.oracleCost σ.outputArity+1+1) = _
  rw [← EncodedKEEncryption.oracleWires_eq_cost]
  ring

theorem query_calls {σ : Signature} {L menu w keyBits kappa Lw context tape : Nat}
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw context+(1+tape)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (queryController (k := menu) M enc query).program.calls = (L+1)*enc.program.calls+5 := by
  rw [queryController_calls,sampleCommonOracle_calls,conditionalController_calls]
  ring

/-- The derivation combines literal, NAND and primitive-output allocation. -/
theorem query_wires_le {σ : Signature} {L menu w keyBits kappa Lw context tape : Nat}
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw context+(1+tape)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (queryController (k := menu) M enc query).wires ≤
      queryWireBudget L menu w keyBits (KE.knownCount kappa Lw) context tape M.gates enc.wires := by
  have hw := (queryController (k := menu) M enc query).program.wire_count
  rw [queryController_constants,queryController_gates,sampleCommonOracle_constants,
    conditionalController_constants,sampleCommonOracle_gates,query_oracleWires] at hw
  have hg := conditionalController_gates_le (L := L) (k := menu) (contextWidth := context) (tapeWidth := tape) enc
  have he : enc.program.constants+enc.program.gates+enc.program.oracleWires ≤ enc.wires := by
    have h := enc.program.wire_count
    omega
  have hem := Nat.mul_le_mul_left (L+1) he
  unfold queryWireBudget nandBudget at *
  change (queryController (k := menu) M enc query).wires ≤ _
  dsimp only [queryInputs] at hw
  nlinarith

/-- Numerical families are explicit and fixed before any query is chosen. -/
def payloadLength {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) : Nat :=
  OriginalAlgorithms.repeatCount N*Config.payloadLength (Generated.config g N)
def witnessLength {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) : Nat := ConcreteKEExtraction.L g N
def knownLength {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) : Nat :=
  KE.knownCount (ConcreteKEExtraction.K g N (payloadLength g N)) (witnessLength g N)
def contextLength {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth dWidth : Nat) : Nat :=
  EncodedOriginalPayload.originalPublicWidth g N keyWidth+dWidth
def tapeLength {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) : Nat :=
  EncodedOriginalPayload.repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)

attribute [local irreducible] Original.queryCircuit EncodedKEEncryption.Concrete.endpointCircuit
  EncodedKEEncryption.encryptionCircuit EncodedOriginalPayload.oraclePayloadCircuit
  EncodedOriginalPayload.generatedCircuit EncodedOriginalPayload.contextCircuit

section Family
variable (s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded fg) (hkey : PolynomiallyBounded keyWidth)
  (hcode : PolynomiallyBounded codeWidth) (hresponse : PolynomiallyBounded responseWidth)
  (hd : PolynomiallyBounded dWidth)
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))

include hm in
theorem payload_polynomiallyBounded : PolynomiallyBounded (fun N => payloadLength (g N) N) :=
  (EncodedOriginalPayload.generated_circuit_polynomiallyBounded s a m g hm).2.1

include hm in
theorem known_polynomiallyBounded : PolynomiallyBounded (fun N => knownLength (g N) N) := by
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hK := generated_kappa_polynomiallyBounded s a m (fun N => payloadLength (g N) N) g hm
    (payload_polynomiallyBounded s a m g hm)
  exact polynomiallyBounded_add hK (polynomiallyBounded_add hL (polynomiallyBounded_const 1))

include hm hkey hd in
theorem context_polynomiallyBounded :
    PolynomiallyBounded (fun N => contextLength (g N) N (keyWidth N) (dWidth N)) := by
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  exact polynomiallyBounded_add
    (EncodedOriginalPayload.originalPublicWidth_polynomiallyBounded s a m keyWidth g hs hm hkey) hd

include hm in
theorem tape_polynomiallyBounded : PolynomiallyBounded (fun N => tapeLength (g N) N) := by
  have hi := (EncodedOriginalPayload.generated_circuit_polynomiallyBounded s a m g hm).1
  apply polynomiallyBounded_of_le hi
  intro N
  unfold tapeLength EncodedOriginalPayload.inputWidth
  omega

include hm in
theorem payloadCircuit_polynomiallyBounded (keyBits known d : Nat → Nat) :
    PolynomiallyBounded (fun N =>
      (EncodedOriginalPayload.oraclePayloadCircuit (g N) N (keyWidth N) (keyBits N) (known N) (d N)).gates) := by
  have h := (EncodedOriginalPayload.generated_circuit_polynomiallyBounded s a m g hm).2.2
  simpa only [EncodedOriginalPayload.oraclePayloadCircuit,EncodedOriginalPayload.contextCircuit_gates,
    EncodedOriginalPayload.generatedCircuit,EncodedOriginalPayload.repeatedCircuit_gates] using h

include hm hr hk hfg hkey hcode hresponse hd in
/-- One monomial simultaneously covers every baseline and every probe index.
The evaluator graph size and actual primitive bit/description widths are the
only assumed bounds; all complete query resources are derived from constructors. -/
theorem query_family_envelope :
    ∃ bound : Monomial, ∀ N (query : KE.Query (ConcreteKEExtraction.L (g N) N)),
      (Original.queryCircuit (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (Nat.clog 2 (payloadLength (g N) N)) (dWidth N) (imageOT N) query).wires+
      (Original.queryCircuit (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (Nat.clog 2 (payloadLength (g N) N)) (dWidth N) (imageOT N) query).program.calls ≤ bound.eval N := by
  let P := fun N => payloadLength (g N) N
  let W := fun N => witnessLength (g N) N
  let K := fun N => knownLength (g N) N
  let C := fun N => contextLength (g N) N (keyWidth N) (dWidth N)
  let T := fun N => tapeLength (g N) N
  let E := fun N => EncodedKEEncryption.Concrete.endpointCircuit
    (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (g N) N (P N) (imageOT N)
  let M := fun N => EncodedOriginalPayload.oraclePayloadCircuit (g N) N (keyWidth N)
    (W N*keyWidth N) (K N) (dWidth N)
  have hP : PolynomiallyBounded P := payload_polynomiallyBounded s a m g hm
  have hW : PolynomiallyBounded W := generated_witness_polynomiallyBounded s a m g hm
  have hK : PolynomiallyBounded K := known_polynomiallyBounded s a m g hm
  have hC : PolynomiallyBounded C := context_polynomiallyBounded s a m keyWidth dWidth g hm hkey hd
  have hT : PolynomiallyBounded T := tape_polynomiallyBounded s a m g hm
  have hMenu : PolynomiallyBounded (fun N => Nat.clog 2 (P N)) :=
    polynomiallyBounded_of_le hP (fun N => WrapperResources.clog_two_le_self (P N))
  have hM : PolynomiallyBounded (fun N => (M N).gates) :=
    payloadCircuit_polynomiallyBounded s a m keyWidth g hm (fun N => W N*keyWidth N) K dWidth
  have hE : PolynomiallyBounded (fun N => (E N).wires) :=
    EncodedKEEncryption.Concrete.generated_encryption_wire_envelope s a m P r k fg keyWidth codeWidth responseWidth
      g hm hP hr hk hfg hkey hcode hresponse imageOT
  have hCipher : PolynomiallyBounded (fun N => EncodedKEEncryption.ciphertextLength
      (W N) (K N) (r N) (codeWidth N) (responseWidth N)) := by
    simp only [EncodedKEEncryption.ciphertextLength, KE.labelBits]
    have hlabel := polynomiallyBounded_add (polynomiallyBounded_const 1) hr
    exact polynomiallyBounded_add hcode
      (polynomiallyBounded_add (polynomiallyBounded_mul hK hlabel)
        (polynomiallyBounded_mul (polynomiallyBounded_mul hW hlabel) hresponse))
  have hCalls : PolynomiallyBounded (fun N => (E N).program.calls) := by
    have hb : PolynomiallyBounded (fun N => 2+W N*(1+r N)) :=
      polynomiallyBounded_add (polynomiallyBounded_const 2)
        (polynomiallyBounded_mul hW (polynomiallyBounded_add (polynomiallyBounded_const 1) hr))
    unfold E EncodedKEEncryption.Concrete.endpointCircuit
    simpa only [EncodedKEEncryption.encryptionCircuit_calls,
      EncodedKEEncryption.calls, KE.labelBits, W, witnessLength,
      KESelectorCircuit.witnessLength, ConcreteKEExtraction.layout, ConcreteKEExtraction.L,
      CompiledPublicStatement.witnessLength_eq] using hb
  have hBwire := queryWireBudget_polynomiallyBounded P (fun N => Nat.clog 2 (P N))
    (fun N => EncodedKEEncryption.ciphertextLength (W N) (K N) (r N) (codeWidth N) (responseWidth N))
    (fun N => W N*keyWidth N) K C T (fun N => (M N).gates) (fun N => (E N).wires)
    hP hMenu hCipher (polynomiallyBounded_mul hW hkey) hK hC hT hM hE
  have hBcalls := polynomiallyBounded_add
    (polynomiallyBounded_mul (polynomiallyBounded_add hP (polynomiallyBounded_const 1)) hCalls)
    (polynomiallyBounded_const 5)
  have hBudget := polynomiallyBounded_add hBwire hBcalls
  obtain ⟨bound,hb⟩ := hBudget
  refine ⟨bound,fun N query => ?_⟩
  have hw := query_wires_le (kappa := ConcreteKEExtraction.K (g N) N (P N))
    (menu := Nat.clog 2 (P N)) (M N) (E N) query
  have hc := query_calls (kappa := ConcreteKEExtraction.K (g N) N (P N))
    (menu := Nat.clog 2 (P N)) (M N) (E N) query
  have h := (Nat.add_le_add_right hw ((queryController (k := Nat.clog 2 (P N)) (M N) (E N) query).program.calls))
  rw [hc] at h
  unfold Original.queryCircuit
  change (queryController (k := Nat.clog 2 (P N)) (M N) (E N) query).wires +
    (queryController (k := Nat.clog 2 (P N)) (M N) (E N) query).program.calls ≤ bound.eval N
  rw [hc]
  exact h.trans (hb N)

end Family
end NuSeal.EncodedCommonOracle.Original.Resources
