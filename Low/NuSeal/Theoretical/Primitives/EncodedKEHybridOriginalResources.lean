import Theoretical.Primitives.EncodedKEHybridOriginal
import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalResources

set_option backward.isDefEq.respectTransparency false

/-! Physical resources of the original KE hybrid common test. Fixed P,d are
literal circuit advice; their bit values never enter the resource envelope.
The actual Comp preprocessor is charged once before the original common DAG. -/
noncomputable section
namespace NuSeal.EncodedKEHybrid.Original.Resources
open EncodedOracleDAG EncodedKEEncryption EncodedOriginalPayload WrapperResources
open NandMachineFamilyResources InnerMatrixScheme
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

section Exact
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (p : OriginalPublic g N keyWidth) (d : EncodedOracleDAG.Bits dWidth)

local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "Lw" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) Lw
local notation "CipherSize" => ciphertextLength Lw KnownSize r codeWidth responseWidth
local notation "Common" => EncodedCommonOracle.Original.circuit (keyWidth := keyWidth)
  (codeWidth := codeWidth) (responseWidth := responseWidth) g N (Nat.clog 2 PSize) dWidth imageOT
local notation "Test" => EncodedKEHybrid.Original.circuit (codeWidth := codeWidth)
  (responseWidth := responseWidth) g N imageOT p d
local notation "Prep" => EncodedOriginalPublicPreprocessing.circuit g N PSize keyWidth dWidth

@[simp] theorem context_constants :
    (contextCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).program.constants =
      originalPublicWidth g N keyWidth+dWidth := by
  simp [contextCircuit,Circuit.ofNand]

@[simp] theorem context_gates :
    (contextCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).program.gates = (Prep).gates := by
  simp [contextCircuit,Circuit.ofNand,NandArithmetic.Circuit.gates]

@[simp] theorem context_calls :
    (contextCircuit (codeWidth := codeWidth) (responseWidth := responseWidth) g N imageOT p d).program.calls = 0 := by
  simp [contextCircuit,Circuit.ofNand]

@[simp] theorem circuit_constants :
    (Test).program.constants = originalPublicWidth g N keyWidth+dWidth+(Common).program.constants := by
  simp only [circuit,Circuit.constants_comp,Circuit.keepInput,context_constants]

@[simp] theorem circuit_gates : (Test).program.gates = (Prep).gates+(Common).program.gates := by
  simp only [circuit,Circuit.gates_comp,Circuit.keepInput,context_gates]

@[simp] theorem circuit_calls : (Test).program.calls = (Common).program.calls := by
  simp only [circuit,Circuit.calls_comp,Circuit.keepInput,context_calls,Nat.zero_add]

theorem circuit_oracleCost
    (price : (EncodedCommonOracle.signature
      (encryptionSignature Lw KnownSize r k fg (ConcreteKEExtraction.cap g N PSize)
        keyWidth codeWidth responseWidth) PSize (Nat.clog 2 PSize) CipherSize
      (originalPublicWidth g N keyWidth+dWidth)
      (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N))).Op → Nat) :
    (Test).program.oracleCost price = (Common).program.oracleCost price := by
  simp [circuit,contextCircuit,Circuit.keepInput,Circuit.ofNand]

theorem circuit_oracleWires : (Test).program.oracleWires = (Common).program.oracleWires := by
  rw [EncodedKEEncryption.oracleWires_eq_cost,circuit_oracleCost,
    ← EncodedKEEncryption.oracleWires_eq_cost]

/-- Input, charged P,d literals, one Comp execution and the common graph are
all included in the physical wire identity. -/
theorem circuit_wires :
    (Test).wires = CipherSize+(originalPublicWidth g N keyWidth+dWidth+(Common).program.constants)+
      ((Prep).gates+(Common).program.gates)+(Common).program.oracleWires := by
  rw [(Test).program.wire_count,circuit_constants,circuit_gates,circuit_oracleWires]

end Exact

section Domination
open EncodedCommonOracle
variable {σ : Signature} {L menu w keyBits kappa Lw context tape : Nat}

/-- Every common-program resource occurs in an actual original query. This
uses constructor identities, never a whole-common efficiency assumption. -/
theorem common_resources_le_query
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw context+(1+tape)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (sampleCommonOracle (k := menu) M enc).program.constants+
      (sampleCommonOracle (k := menu) M enc).program.gates+
      (sampleCommonOracle (k := menu) M enc).program.oracleWires+
      (sampleCommonOracle (k := menu) M enc).program.calls ≤
        (queryController (k := menu) M enc query).wires+
          (queryController (k := menu) M enc query).program.calls := by
  have ho : (queryController (k := menu) M enc query).program.oracleWires =
      enc.program.oracleWires+(sampleCommonOracle (k := menu) M enc).program.oracleWires := by
    rw [EncodedKEEncryption.oracleWires_eq_cost,queryController_oracleCost]
    change enc.program.oracleCost σ.outputArity+
      (sampleCommonOracle (k := menu) M enc).program.oracleCost
        (signature σ L menu w context tape).outputArity = _
    rw [← EncodedKEEncryption.oracleWires_eq_cost,← EncodedKEEncryption.oracleWires_eq_cost]
  have hw := (queryController (k := menu) M enc query).program.wire_count
  rw [queryController_constants,queryController_gates,ho] at hw
  rw [queryController_calls]
  omega

end Domination

section Family
variable (s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded fg) (hkey : PolynomiallyBounded keyWidth)
  (hcode : PolynomiallyBounded codeWidth) (hresponse : PolynomiallyBounded responseWidth)
  (hd : PolynomiallyBounded dWidth)
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))

include hm hr hcode hresponse in
theorem ciphertext_polynomiallyBounded :
    PolynomiallyBounded (fun N => ciphertextLength
      (ConcreteKEExtraction.L (g N) N)
      (KE.knownCount (ConcreteKEExtraction.K (g N) N
        (EncodedCommonOracle.Original.Resources.payloadLength (g N) N)) (ConcreteKEExtraction.L (g N) N))
      (r N) (codeWidth N) (responseWidth N)) := by
  have hW := generated_witness_polynomiallyBounded s a m g hm
  have hK := EncodedCommonOracle.Original.Resources.known_polynomiallyBounded s a m g hm
  have hLabel := polynomiallyBounded_add (polynomiallyBounded_const 1) hr
  have hb := polynomiallyBounded_add hcode
    (polynomiallyBounded_add (polynomiallyBounded_mul hK hLabel)
      (polynomiallyBounded_mul (polynomiallyBounded_mul hW hLabel) hresponse))
  simpa only [ciphertextLength, KE.labelBits, ConcreteKEExtraction.L,
    EncodedCommonOracle.Original.Resources.knownLength,
    EncodedCommonOracle.Original.Resources.witnessLength] using hb

include hm hr hk hfg hkey hcode hresponse hd in
/-- One envelope covers all literal public samples and all descriptions. Its
only premises bound the source graph and the actual primitive bit widths. -/
theorem wire_calls_family_envelope :
    ∃ bound : Monomial, ∀ N (p : OriginalPublic (g N) N (keyWidth N)) (d : EncodedOracleDAG.Bits (dWidth N)),
      (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (imageOT N) p d).wires+
      (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (imageOT N) p d).program.calls ≤ bound.eval N := by
  let P := fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N
  let C := fun N => originalPublicWidth (g N) N (keyWidth N)+dWidth N
  let H := fun N => (EncodedOriginalPublicPreprocessing.circuit (g N) N (P N) (keyWidth N) (dWidth N)).gates
  let W := fun N => ConcreteKEExtraction.L (g N) N
  let K := fun N => KE.knownCount (ConcreteKEExtraction.K (g N) N (P N)) (W N)
  let cipher := fun N => ciphertextLength (W N) (K N) (r N) (codeWidth N) (responseWidth N)
  have hC : PolynomiallyBounded C :=
    EncodedCommonOracle.Original.Resources.context_polynomiallyBounded s a m keyWidth dWidth g hm hkey hd
  have hH : PolynomiallyBounded H :=
    EncodedOriginalPublicPreprocessing.gates_polynomiallyBounded s a m P keyWidth dWidth g hm
  have hCipher : PolynomiallyBounded cipher :=
    ciphertext_polynomiallyBounded s a m r codeWidth responseWidth g hm hr hcode hresponse
  obtain ⟨queryBound,hquery⟩ := EncodedCommonOracle.Original.Resources.query_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT
  have hbudget := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hCipher hC) hH)
    (show PolynomiallyBounded (fun N => queryBound.eval N) from ⟨queryBound,fun _ => Nat.le_refl _⟩)
  obtain ⟨bound,hbound⟩ := hbudget
  refine ⟨bound,fun N p d => ?_⟩
  have hcommon := common_resources_le_query (menu := Nat.clog 2 (P N))
    (kappa := ConcreteKEExtraction.K (g N) N (P N))
    (EncodedOriginalPayload.oraclePayloadCircuit (g N) N (keyWidth N) (W N*keyWidth N) (K N) (dWidth N))
    (EncodedKEEncryption.Concrete.endpointCircuit
      (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
      (g N) N (P N) (imageOT N)) (Sum.inl false)
  have hq := hquery N (Sum.inl false)
  have hw := circuit_wires (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (g N) N (imageOT N) p d
  have hc := circuit_calls (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (g N) N (imageOT N) p d
  change _ ≤ queryBound.eval N at hq
  have hsum :
      (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (imageOT N) p d).wires+
      (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (imageOT N) p d).program.calls ≤ cipher N+C N+H N+queryBound.eval N := by
    rw [hc,hw]
    change cipher N+(C N+_)+(H N+_)+_+_ ≤ _
    have hb := hcommon.trans hq
    change (EncodedCommonOracle.Original.circuit
      (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
      (g N) N (Nat.clog 2 (P N)) (dWidth N) (imageOT N)).program.constants+
      (EncodedCommonOracle.Original.circuit
      (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
      (g N) N (Nat.clog 2 (P N)) (dWidth N) (imageOT N)).program.gates+
      (EncodedCommonOracle.Original.circuit
      (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
      (g N) N (Nat.clog 2 (P N)) (dWidth N) (imageOT N)).program.oracleWires+
      (EncodedCommonOracle.Original.circuit
      (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
      (g N) N (Nat.clog 2 (P N)) (dWidth N) (imageOT N)).program.calls ≤ queryBound.eval N at hb
    dsimp only [P,C,H,W,K,cipher,EncodedCommonOracle.Original.Resources.payloadLength] at hb ⊢
    omega
  exact hsum.trans (hbound N)

include hm hr hk hfg hkey hcode hresponse hd in
/-- Input width and every source resource category are jointly bounded,
uniformly over the entire original nonuniform P,d advice family. -/
theorem source_family_envelope :
    ∃ bound : Monomial, ∀ N (p : OriginalPublic (g N) N (keyWidth N)) (d : EncodedOracleDAG.Bits (dWidth N)),
      let test := EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N) (responseWidth := responseWidth N)
        (g N) N (imageOT N) p d
      ciphertextLength (ConcreteKEExtraction.L (g N) N)
        (KE.knownCount (ConcreteKEExtraction.K (g N) N
          (EncodedCommonOracle.Original.Resources.payloadLength (g N) N)) (ConcreteKEExtraction.L (g N) N))
        (r N) (codeWidth N) (responseWidth N)+test.program.constants+test.program.gates+
        test.program.calls+test.program.oracleWires+test.wires ≤ bound.eval N := by
  obtain ⟨bound,hbound⟩ := wire_calls_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT
  obtain ⟨doubleBound,hdouble⟩ := polynomiallyBounded_mul (polynomiallyBounded_const 2)
    (show PolynomiallyBounded (fun N => bound.eval N) from ⟨bound,fun _ => Nat.le_refl _⟩)
  refine ⟨doubleBound,fun N p d => ?_⟩
  dsimp only
  have hw := (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (g N) N (imageOT N) p d).program.wire_count
  have hb := hbound N p d
  have hdbl := hdouble N
  dsimp only [EncodedCommonOracle.Original.Resources.payloadLength] at *
  omega

end Family
end NuSeal.EncodedKEHybrid.Original.Resources
