import Theoretical.Transfer.Classical.EncodedClassicalOriginalProgramsResources
import Theoretical.Transfer.Classical.EncodedClassicalOriginalAdmissionClass
import Theoretical.Primitives.EncodedKEHybridAdmissionPrograms

/-! The exact original KE endpoint tests are realized by actual classical
NAND programs on the same encoded inputs and complete random tapes. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalAdmission
open EncodedOracleDAG FiniteRealLaw EncodedClassicalOriginalPrograms WrapperResources
open EncodedOriginalQuantumPrograms hiding Programs
open EncodedOriginalPayload hiding Bits
open EncodedKEHybridAdmission hiding AllowedTest allowedTest_family_programs

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  {ImageST ImageResponse : Type*}

local notation "Lw" => ConcreteKEExtraction.L g N
local notation "Known" => knownWidth g N
local notation "PSize" => payloadWidth g N

variable (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

/-- No semantic test is stored in this primitive: it is compiled finite code. -/
def senderPrimitive (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known)
    (context : Garbling.Output (Lw+Known) (Bits r) (Bits codeWidth))
    (j : KE.Calls Lw r) : ClassicalOracleBackend.Primitive responseWidth 1 :=
  ClassicalOracleBackend.compiledPrimitive p.commonImplementation
    (senderSource imageOT pub d selector input context j)

def receiverPrimitive (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known) (j : Fin (Lw+Known)) :
    ClassicalOracleBackend.Primitive k 1 :=
  ClassicalOracleBackend.compiledPrimitive p.commonImplementation
    (receiverSource imageOT pub d selector input j)

def ioPrimitive (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (labels : Garbling.Labels (Lw+Known) (Bits r)) :
    ClassicalOracleBackend.Primitive codeWidth 1 :=
  ClassicalOracleBackend.compiledPrimitive p.commonImplementation (ioSource imageOT pub d selector labels)

set_option backward.isDefEq.respectTransparency false in
theorem senderPrimitive_law_eq (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known)
    (context : Garbling.Output (Lw+Known) (Bits r) (Bits codeWidth)) (j : KE.Calls Lw r) (challenge : Bits responseWidth) :
    (senderPrimitive p imageOT pub d selector input context j).law challenge =
      (EncodedKEHybridAdmission.senderPrimitive p.toQuantum imageOT pub d selector input context j).law challenge := by
  rw [senderPrimitive, ClassicalOracleBackend.compiledPrimitive_law, p.commonImplementation_law_eq,
    EncodedKEHybridAdmission.senderPrimitive, QuantumOracleBackend.flatCompile_law]

set_option backward.isDefEq.respectTransparency false in
theorem receiverPrimitive_law_eq (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (input : Bits Known) (j : Fin (Lw+Known)) (challenge : Bits k) :
    (receiverPrimitive p imageOT pub d selector input j).law challenge =
      (EncodedKEHybridAdmission.receiverPrimitive p.toQuantum imageOT pub d selector input j).law challenge := by
  rw [receiverPrimitive, ClassicalOracleBackend.compiledPrimitive_law, p.commonImplementation_law_eq,
    EncodedKEHybridAdmission.receiverPrimitive, QuantumOracleBackend.flatCompile_law]

set_option backward.isDefEq.respectTransparency false in
theorem ioPrimitive_law_eq (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits Lw) (labels : Garbling.Labels (Lw+Known) (Bits r)) (challenge : Bits codeWidth) :
    (ioPrimitive p imageOT pub d selector labels).law challenge =
      (EncodedKEHybridAdmission.ioPrimitive p.toQuantum imageOT pub d selector labels).law challenge := by
  rw [ioPrimitive, ClassicalOracleBackend.compiledPrimitive_law, p.commonImplementation_law_eq,
    EncodedKEHybridAdmission.ioPrimitive, QuantumOracleBackend.flatCompile_law]

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]

/-- Once their measured resource inequalities have been derived, the three
constructed primitives satisfy literally every field of EndpointAdmissible. -/
theorem endpointAdmissible_of_measuredResources
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (bound : Monomial) (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (selector : Bits (ConcreteKEExtraction.L g N)) (input : Bits (knownWidth g N))
    (hsender : ∀ context j,
      (senderPrimitive p imageOT pub d selector input context j).measuredResource ≤ bound.eval N)
    (hreceiver : ∀ j,
      (receiverPrimitive p imageOT pub d selector input j).measuredResource ≤ bound.eval N)
    (hio : ∀ labels,
      (ioPrimitive p imageOT pub d selector labels).measuredResource ≤ bound.eval N) :
    KE.EndpointAdmissible (p.outer.toOT hcorrect) imageOT.toOT.first
      ((fun C => p.toQuantum.gcIO.law (GarblingCircuit.description C)) ∘
        GarblingCircuit.optionCode imageOT.firstCircuit)
      (ConcreteKEExtraction.circuit g N (payloadWidth g N)) pub.2 selector input
      (originalTest p.toQuantum imageOT hcorrect pub d)
      (AllowedTest bound N responseWidth) (fun _ => AllowedTest bound N k)
      (AllowedTest bound N codeWidth) := by
  constructor
  · intro context j
    exact ⟨senderPrimitive p imageOT pub d selector input context j,
      hsender context j, fun challenge => by
        rw [senderPrimitive_law_eq]
        exact EncodedKEHybridAdmission.senderPrimitive_law p.toQuantum imageOT hcorrect
          pub d selector input context j challenge⟩
  · intro j
    exact ⟨receiverPrimitive p imageOT pub d selector input j,
      hreceiver j, fun challenge => by
        rw [receiverPrimitive_law_eq]
        exact EncodedKEHybridAdmission.receiverPrimitive_law p.toQuantum imageOT hcorrect
          pub d selector input j challenge⟩
  · intro mask selected
    exact ⟨ioPrimitive p imageOT pub d selector
        (Garbling.selectedLabels (xorMask (KE.joinInput selector input) mask) selected),
      hio _, fun challenge => by
        rw [ioPrimitive_law_eq]
        exact EncodedKEHybridAdmission.ioPrimitive_law p.toQuantum imageOT hcorrect
          pub d selector _ challenge⟩

end NuSeal.EncodedClassicalOriginalAdmission

#print axioms NuSeal.EncodedClassicalOriginalAdmission.senderPrimitive
#print axioms NuSeal.EncodedClassicalOriginalAdmission.receiverPrimitive
#print axioms NuSeal.EncodedClassicalOriginalAdmission.ioPrimitive
#print axioms NuSeal.EncodedClassicalOriginalAdmission.senderPrimitive_law_eq
#print axioms NuSeal.EncodedClassicalOriginalAdmission.receiverPrimitive_law_eq
#print axioms NuSeal.EncodedClassicalOriginalAdmission.ioPrimitive_law_eq
#print axioms NuSeal.EncodedClassicalOriginalAdmission.endpointAdmissible_of_measuredResources
