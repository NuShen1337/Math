import Theoretical.Primitives.EncodedKEHybridAdmissionPrograms
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatBudget

/-! Finite-index admission is witnessed by an actual finite quantum program.
The bound charges code, literals, gates, classical wires, and quantum workspace.
Equality of finite laws alone never implies membership in this class. -/
noncomputable section
namespace NuSeal.EncodedKEHybridAdmission
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms WrapperResources
open EncodedOriginalPayload hiding Bits

/-- One Boolean challenge test with a concrete bounded-program witness. -/
def AllowedTest (bound : Monomial) (N width : Nat) (test : Test (Bits width)) : Prop :=
  ∃ program : QuantumOracleBackend.Primitive width 1,
    program.measuredResource ≤ bound.eval N ∧
      ∀ challenge, (program.law challenge).map (fun y => y 0) = test challenge

/-- Increasing a fixed resource envelope preserves each original test. -/
theorem AllowedTest.mono {small large : Monomial} {N width : Nat}
    {test : Test (Bits width)} (hbound : small.eval N ≤ large.eval N)
    (h : AllowedTest small N width test) : AllowedTest large N width test := by
  obtain ⟨program,hprogram,hexact⟩ := h
  exact ⟨program,hprogram.trans hbound,hexact⟩

/-- Selecting any admitted test at every index gives one genuinely polynomial
family of finite programs, with the same bound fixed before those choices. -/
theorem allowedTest_family_programs {width : Nat → Nat} (bound : Monomial)
    (test : ∀ N, Test (Bits (width N)))
    (hadmitted : ∀ N, AllowedTest bound N (width N) (test N)) :
    ∃ program : QuantumOracleBackend.Family width (fun _ => 1),
      QuantumOracleBackend.PolynomialFamily program ∧
        ∀ N challenge, ((program N).law challenge).map (fun y => y 0) = test N challenge := by
  choose program hbound hexact using hadmitted
  exact ⟨program,⟨bound,hbound⟩,hexact⟩

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  {ImageST ImageResponse : Type*}
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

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
      ((fun C => p.gcIO.law (GarblingCircuit.description C)) ∘
        GarblingCircuit.optionCode imageOT.firstCircuit)
      (ConcreteKEExtraction.circuit g N (payloadWidth g N)) pub.2 selector input
      (originalTest p imageOT hcorrect pub d)
      (AllowedTest bound N responseWidth) (fun _ => AllowedTest bound N k)
      (AllowedTest bound N codeWidth) := by
  constructor
  · intro context j
    exact ⟨senderPrimitive p imageOT pub d selector input context j,
      hsender context j,senderPrimitive_law p imageOT hcorrect pub d selector input context j⟩
  · intro j
    exact ⟨receiverPrimitive p imageOT pub d selector input j,
      hreceiver j,receiverPrimitive_law p imageOT hcorrect pub d selector input j⟩
  · intro mask selected
    exact ⟨ioPrimitive p imageOT pub d selector
        (Garbling.selectedLabels (xorMask (KE.joinInput selector input) mask) selected),
      hio _,ioPrimitive_law p imageOT hcorrect pub d selector _⟩

end NuSeal.EncodedKEHybridAdmission

#print axioms NuSeal.EncodedKEHybridAdmission.AllowedTest
#print axioms NuSeal.EncodedKEHybridAdmission.AllowedTest.mono
#print axioms NuSeal.EncodedKEHybridAdmission.endpointAdmissible_of_measuredResources

#print axioms NuSeal.EncodedKEHybridAdmission.allowedTest_family_programs
