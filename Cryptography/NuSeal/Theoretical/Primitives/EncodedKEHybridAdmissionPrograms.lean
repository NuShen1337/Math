import Theoretical.Transfer.Encoded.EncodedOriginalQuantumCommon
import Theoretical.Primitives.EncodedKEHybridEndpointResources
import Theoretical.Circuits.EncodedKEHybridReceiverCircuit

set_option backward.isDefEq.respectTransparency false

/-! Actual finite instruction lists for all three original KE endpoint tests.
Their common suffix contains charged P,d literals and the actual Comp circuit.
All semantic laws below are derived from the supplied algorithms' finite code. -/
noncomputable section
namespace NuSeal.EncodedKEHybridAdmission
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  {ImageST ImageResponse : Type*}

local notation "Lw" => ConcreteKEExtraction.L g N
local notation "Known" => knownWidth g N
local notation "PSize" => payloadWidth g N
local notation "Cap" => ConcreteKEExtraction.cap g N PSize

/-- Every supplied context bit is present in the sender source's literal table. -/
def senderSource (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known)
    (context : Garbling.Output (Lw+Known) (Bits r) (Bits codeWidth))
    (j : KE.Calls Lw r) :=
  EncodedKEHybrid.senderEndpointCircuit _ (freshWidth g N r) (descriptorWidth g N r k fg)
    pub.2 selector input context j
    (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N imageOT pub d)

/-- The receiver source constructs physical image and GC preprocessing code. -/
def receiverSource (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known) (j : Fin (Lw+Known)) :=
  EncodedKEHybridReceiver.receiverCircuit _ imageOT.firstCircuit
    (ConcreteKEExtraction.circuit g N PSize) pub.2 selector input j
    (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N imageOT pub d)

/-- Arbitrary selected labels are charged literal advice in the IO source. -/
def ioSource (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (labels : Garbling.Labels (Lw+Known) (Bits r)) :=
  EncodedKEHybrid.ioTestCircuit _ (freshWidth g N r) (descriptorWidth g N r k fg)
    pub.2 selector labels
    (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N imageOT pub d)

variable (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

/-- No semantic test is stored in this primitive: it is compiled finite code. -/
def senderPrimitive (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known)
    (context : Garbling.Output (Lw+Known) (Bits r) (Bits codeWidth))
    (j : KE.Calls Lw r) : QuantumOracleBackend.Primitive responseWidth 1 :=
  QuantumOracleBackend.flatCompile p.commonImplementation
    (senderSource imageOT pub d selector input context j)

def receiverPrimitive (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known) (j : Fin (Lw+Known)) :
    QuantumOracleBackend.Primitive k 1 :=
  QuantumOracleBackend.flatCompile p.commonImplementation
    (receiverSource imageOT pub d selector input j)

def ioPrimitive (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (labels : Garbling.Labels (Lw+Known) (Bits r)) :
    QuantumOracleBackend.Primitive codeWidth 1 :=
  QuantumOracleBackend.flatCompile p.commonImplementation (ioSource imageOT pub d selector labels)

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]

/-- The literal original common test, with the unchanged decoder input word. -/
def originalTest (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    Test (ConcreteKEExtraction.Cipher g N PSize r (Bits codeWidth) (Bits responseWidth)) :=
  (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode
    (pub,d)).commonOracle (nextPowerOfTwo PSize)

theorem senderPrimitive_law (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (hcorrect : p.outer.Correct) (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known)
    (context : Garbling.Output (Lw+Known) (Bits r) (Bits codeWidth)) (j : KE.Calls Lw r)
    (challenge : Bits responseWidth) :
    ((senderPrimitive p imageOT pub d selector input context j).law challenge).map (fun y => y 0) =
      (KE.encryptionExperiment (p.outer.toOT hcorrect) imageOT.toOT.first
        ((fun C => p.gcIO.law (GarblingCircuit.description C)) ∘
          GarblingCircuit.optionCode imageOT.firstCircuit)
        (ConcreteKEExtraction.circuit g N PSize) pub.2 input).zeroChallengeTest
        selector context j (originalTest p imageOT hcorrect pub d) challenge := by
  rw [senderPrimitive,QuantumOracleBackend.flatCompile_law,p.commonImplementation_semantics hcorrect]
  exact EncodedKEHybrid.senderEndpointCircuit_exact (p.outer.toOT hcorrect) p.gcIO.law _
    imageOT.toOT.first _ (ConcreteKEExtraction.circuit g N PSize) pub.2 selector input context j _
    (originalTest p imageOT hcorrect pub d)
    (fun ct => EncodedKEHybrid.Original.circuit_encoded_law g N (p.outer.toOT hcorrect)
      imageOT p.gcIO.law p.rawDecode pub d ct) challenge

theorem receiverPrimitive_law (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (hcorrect : p.outer.Correct) (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known) (j : Fin (Lw+Known)) (challenge : Bits k) :
    ((receiverPrimitive p imageOT pub d selector input j).law challenge).map (fun y => y 0) =
      ProductHybrid.challengeTest (uniform (KE.ImageTape r))
        (Garbling.hiddenEncoder imageOT.toOT.first j.val) j
        (Garbling.receiverTest imageOT.toOT.first
          ((fun C => p.gcIO.law (GarblingCircuit.description C)) ∘
            GarblingCircuit.optionCode imageOT.firstCircuit)
          (ConcreteKEExtraction.circuit g N PSize) (KE.joinInput selector input)
          (KE.garblingTest (p.outer.toOT hcorrect) pub.2 selector
            (originalTest p imageOT hcorrect pub d))) challenge := by
  rw [receiverPrimitive,QuantumOracleBackend.flatCompile_law,p.commonImplementation_semantics hcorrect]
  exact EncodedKEHybridReceiver.receiverCircuit_exact _ _ (p.outer.toOT hcorrect) p.gcIO.law
    imageOT.firstCircuit (ConcreteKEExtraction.circuit g N PSize) pub.2 selector input j _
    (originalTest p imageOT hcorrect pub d)
    (fun ct => EncodedKEHybrid.Original.circuit_encoded_law g N (p.outer.toOT hcorrect)
      imageOT p.gcIO.law p.rawDecode pub d ct) challenge

theorem ioPrimitive_law (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (hcorrect : p.outer.Correct) (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (labels : Garbling.Labels (Lw+Known) (Bits r)) (challenge : Bits codeWidth) :
    ((ioPrimitive p imageOT pub d selector labels).law challenge).map (fun y => y 0) =
      Garbling.codeTest labels (KE.garblingTest (p.outer.toOT hcorrect) pub.2 selector
        (originalTest p imageOT hcorrect pub d)) challenge := by
  rw [ioPrimitive,QuantumOracleBackend.flatCompile_law,p.commonImplementation_semantics hcorrect]
  exact EncodedKEHybrid.ioTestCircuit_exact (p.outer.toOT hcorrect) p.gcIO.law _ pub.2 selector labels _
    (originalTest p imageOT hcorrect pub d)
    (fun ct => EncodedKEHybrid.Original.circuit_encoded_law g N (p.outer.toOT hcorrect)
      imageOT p.gcIO.law p.rawDecode pub d ct) challenge

end NuSeal.EncodedKEHybridAdmission

#print axioms NuSeal.EncodedKEHybridAdmission.senderSource
#print axioms NuSeal.EncodedKEHybridAdmission.receiverSource
#print axioms NuSeal.EncodedKEHybridAdmission.ioSource
#print axioms NuSeal.EncodedKEHybridAdmission.senderPrimitive
#print axioms NuSeal.EncodedKEHybridAdmission.receiverPrimitive
#print axioms NuSeal.EncodedKEHybridAdmission.ioPrimitive
#print axioms NuSeal.EncodedKEHybridAdmission.originalTest
#print axioms NuSeal.EncodedKEHybridAdmission.senderPrimitive_law
#print axioms NuSeal.EncodedKEHybridAdmission.receiverPrimitive_law
#print axioms NuSeal.EncodedKEHybridAdmission.ioPrimitive_law
