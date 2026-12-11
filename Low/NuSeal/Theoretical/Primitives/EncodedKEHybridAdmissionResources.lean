import Theoretical.Primitives.EncodedKEHybridEndpointResources
import Theoretical.Circuits.EncodedKEHybridReceiverCircuit
import Theoretical.Primitives.EncodedKEHybridOriginalResources
import Theoretical.Transfer.Encoded.EncodedOriginalControllerResourcesSyntax
import Theoretical.Circuits.QuantumOracleBackendFlatDAG
import Theoretical.Circuits.GCProgramSerializationMachine

/-! Uniform source budgets for the original KE challenge reductions. Every
literal context, key, selector, label and index is chosen after one common
monomial envelope. Only primitive prices and public dimensions are assumed. -/
noncomputable section
namespace NuSeal.EncodedKEHybrid.AdmissionResources
open EncodedOracleDAG EncodedKEEncryption WrapperResources NandMachineFamilyResources
open InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- All source quantities needed by physical flat compilation, including its
weighted primitive cost. -/
def sourceSize {σ : Signature} {n : Nat} (c : Circuit σ n 1) (price : σ.Op → Nat) : Nat :=
  n+1+c.wires+QuantumOracleBackend.flatSteps c.program+c.program.oracleCost price

theorem sourceSize_le {σ : Signature} {n : Nat} (c : Circuit σ n 1)
    (price : σ.Op → Nat) (I W C D : Nat)
    (_hi : n ≤ I) (hw : c.wires ≤ W) (hc : c.program.calls ≤ C)
    (hp : ∀ op, price op ≤ D) :
    sourceSize c price ≤ I+1+2*W+C+C*D := by
  have hcost := EncodedExtractionController.Resources.program_cost_le_calls c.program price D hp
  have hmul := Nat.mul_le_mul_right D hc
  have hwire := c.program.wire_count
  unfold sourceSize QuantumOracleBackend.flatSteps
  omega

/-- A public-dimensional upper bound shared by sender, gcIO and receiver DAGs. -/
def wireBudget (Lw known r k fg cg keyWidth codeWidth responseWidth B : Nat) : Nat :=
  (responseWidth+codeWidth+k)+
    (senderAdviceWidth Lw known r keyWidth codeWidth+
      ((Lw+known)*(1+r)+postAdviceWidth Lw keyWidth))+
    ((Lw+known)+3+postAdviceWidth Lw keyWidth)+
    EncodedKEHybridReceiver.preparationBound (Lw+known) r k fg cg+
    (freshLength (Lw+known) r+codeWidth+(Lw*KE.labelBits r)*responseWidth)+B

def callBudget (Lw r B : Nat) : Nat := 2+Lw*KE.labelBits r+B

def dimensionalBudget (Lw known r k fg cg keyWidth codeWidth responseWidth B D : Nat) : Nat :=
  responseWidth+codeWidth+k+1+
    2*wireBudget Lw known r k fg cg keyWidth codeWidth responseWidth B+
    callBudget Lw r B+callBudget Lw r B*D

section Pointwise
variable {Lw known r k fg cg keyWidth codeWidth responseWidth : Nat}
    (τ : Signature)
    (final : Circuit (sumSignature
      (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth) τ)
      (ciphertextLength Lw known r codeWidth responseWidth) 1)
    (price : (sumSignature
      (encryptionSignature Lw known r k fg cg keyWidth codeWidth responseWidth) τ).Op → Nat)
    (B D : Nat) (hfinal : final.wires+final.program.calls ≤ B)
    (hprice : ∀ op, price op ≤ D)
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) (x : Bits known)

local notation "Fresh" => freshLength (Lw+known) r
local notation "Desc" => gcWidth Lw known r k fg cg
local notation "Budget" => dimensionalBudget Lw known r k fg cg keyWidth codeWidth responseWidth B D

include hfinal hprice

theorem sender_sourceSize_le
    (context : Garbling.Output (Lw+known) (Bits r) (Bits codeWidth)) (j : KE.Calls Lw r) :
    sourceSize (senderEndpointCircuit τ Fresh Desc keys selector x context j final) price ≤ Budget := by
  apply sourceSize_le _ price (responseWidth+codeWidth+k)
    (wireBudget Lw known r k fg cg keyWidth codeWidth responseWidth B)
    (callBudget Lw r B) D
  · omega
  · rw [senderEndpointCircuit_wires]
    have hw := final.program.wire_count
    unfold wireBudget
    omega
  · rw [senderEndpointCircuit_calls]
    unfold callBudget
    omega
  · exact hprice

theorem io_sourceSize_le
    (labels : Garbling.Labels (Lw+known) (Bits r)) :
    sourceSize (ioTestCircuit τ Fresh Desc keys selector labels final) price ≤ Budget := by
  apply sourceSize_le _ price (responseWidth+codeWidth+k)
    (wireBudget Lw known r k fg cg keyWidth codeWidth responseWidth B)
    (callBudget Lw r B) D
  · omega
  · rw [ioTestCircuit_wires]
    have hw := final.program.wire_count
    unfold wireBudget
    omega
  · rw [ioTestCircuit_calls]
    unfold callBudget
    omega
  · exact hprice

theorem receiver_sourceSize_le
    (f : GarblingCircuit.Bounded (1+r) k fg)
    (c : GarblingCircuit.OptionCircuit (Lw+known) cg) (j : Fin (Lw+known)) :
    sourceSize (EncodedKEHybridReceiver.receiverCircuit τ f c keys selector x j final) price ≤ Budget := by
  apply sourceSize_le _ price (responseWidth+codeWidth+k)
    (wireBudget Lw known r k fg cg keyWidth codeWidth responseWidth B)
    (callBudget Lw r B) D
  · omega
  · have h := EncodedKEHybridReceiver.receiverCircuit_wires_le τ f c keys selector x j final
    have hw := final.program.wire_count
    dsimp only [EncodedKEHybridReceiver.freshLength] at h
    unfold wireBudget
    exact h.trans (by omega)
  · rw [EncodedKEHybridReceiver.receiverCircuit_calls]
    unfold callBudget
    omega
  · exact hprice

end Pointwise

theorem preparationBound_polynomiallyBounded
    (a r k fg cg : Nat → Nat)
    (ha : PolynomiallyBounded a) (hr : PolynomiallyBounded r)
    (hk : PolynomiallyBounded k) (hf : PolynomiallyBounded fg) (hc : PolynomiallyBounded cg) :
    PolynomiallyBounded (fun N => EncodedKEHybridReceiver.preparationBound
      (a N) (r N) (k N) (fg N) (cg N)) := by
  have hs := GCProgramSerialization.serializationBound_polynomiallyBounded a r k fg cg ha hr hk hf hc
  unfold EncodedKEHybridReceiver.preparationBound
  repeat' first | assumption | apply polynomiallyBounded_add | apply polynomiallyBounded_mul |
    exact polynomiallyBounded_const _

theorem dimensionalBudget_polynomiallyBounded
    (Lw known r k fg cg keyWidth codeWidth responseWidth B D : Nat → Nat)
    (hL : PolynomiallyBounded Lw) (hknown : PolynomiallyBounded known)
    (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
    (hf : PolynomiallyBounded fg) (hc : PolynomiallyBounded cg)
    (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
    (hresponse : PolynomiallyBounded responseWidth)
    (hB : PolynomiallyBounded B) (hD : PolynomiallyBounded D) :
    PolynomiallyBounded (fun N => dimensionalBudget (Lw N) (known N) (r N) (k N)
      (fg N) (cg N) (keyWidth N) (codeWidth N) (responseWidth N) (B N) (D N)) := by
  have hprep := preparationBound_polynomiallyBounded (fun N => Lw N+known N)
    r k fg cg (polynomiallyBounded_add hL hknown) hr hk hf hc
  unfold dimensionalBudget wireBudget callBudget senderAdviceWidth senderPublicWidth
    postAdviceWidth freshLength KE.labelBits
  repeat' first | assumption | apply polynomiallyBounded_add | apply polynomiallyBounded_mul |
    exact polynomiallyBounded_const _

section OriginalFamily
variable (s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
    (hfg : PolynomiallyBounded fg) (hkey : PolynomiallyBounded keyWidth)
    (hcode : PolynomiallyBounded codeWidth) (hresponse : PolynomiallyBounded responseWidth)
    (hd : PolynomiallyBounded dWidth)
    {ImageST ImageResponse : Nat → Type*}
    (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
    (primitiveBound : Monomial)

include hm hr hk hfg hkey hcode hresponse hd in
/-- One monomial bounds all three original hybrid source circuits before any
nonuniform P,d advice, keys, selectors, labels, contexts or indices are chosen.
The receiver's actual first-message and C_KE circuits are valid special cases
of the dimensionally bounded f,c syntax quantified in the last conjunct. -/
theorem original_family_envelope :
    ∃ bound : Monomial, ∀ N (p : OriginalPublic (g N) N (keyWidth N)) (d : Bits (dWidth N)),
      let Lw := ConcreteKEExtraction.L (g N) N
      let payload := EncodedCommonOracle.Original.Resources.payloadLength (g N) N
      let known := KE.knownCount (ConcreteKEExtraction.K (g N) N payload) Lw
      let cg := ConcreteKEExtraction.cap (g N) N payload
      let τ := EncodedCommonOracle.backendSignature payload (Nat.clog 2 payload)
        (ciphertextLength Lw known (r N) (codeWidth N) (responseWidth N))
        (originalPublicWidth (g N) N (keyWidth N)+dWidth N)
        (repeatedTapeWidth (Generated.config (g N) N) (OriginalAlgorithms.repeatCount N))
      let final := EncodedKEHybrid.Original.circuit (codeWidth := codeWidth N)
        (responseWidth := responseWidth N) (g N) N (imageOT N) p d
      ∀ (price : (sumSignature
        (encryptionSignature Lw known (r N) (k N) (fg N) cg (keyWidth N) (codeWidth N) (responseWidth N)) τ).Op → Nat),
      (∀ op, price op ≤ primitiveBound.eval N) →
      ∀ (keys : Fin Lw → Bits (keyWidth N)) (selector : Bits Lw) (x : Bits known),
        (∀ (context : Garbling.Output (Lw+known) (Bits (r N)) (Bits (codeWidth N))) (j : KE.Calls Lw (r N)),
          sourceSize (senderEndpointCircuit τ (freshLength (Lw+known) (r N))
            (gcWidth Lw known (r N) (k N) (fg N) cg) keys selector x context j final) price ≤ bound.eval N) ∧
        (∀ (labels : Garbling.Labels (Lw+known) (Bits (r N))),
          sourceSize (ioTestCircuit τ (freshLength (Lw+known) (r N))
            (gcWidth Lw known (r N) (k N) (fg N) cg) keys selector labels final) price ≤ bound.eval N) ∧
        (∀ (f : GarblingCircuit.Bounded (1+r N) (k N) (fg N))
            (c : GarblingCircuit.OptionCircuit (Lw+known) cg) (j : Fin (Lw+known)),
          sourceSize (EncodedKEHybridReceiver.receiverCircuit τ f c keys selector x j final) price ≤ bound.eval N) := by
  let P := fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N
  let Lw := fun N => ConcreteKEExtraction.L (g N) N
  let K := fun N => KE.knownCount (ConcreteKEExtraction.K (g N) N (P N)) (Lw N)
  let cg := fun N => ConcreteKEExtraction.cap (g N) N (P N)
  have hL : PolynomiallyBounded Lw := generated_witness_polynomiallyBounded s a m g hm
  have hK : PolynomiallyBounded K := EncodedCommonOracle.Original.Resources.known_polynomiallyBounded s a m g hm
  have hP : PolynomiallyBounded P := EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm
  have hcg : PolynomiallyBounded cg :=
    GCProgramSerialization.Concrete.generated_capacity_polynomiallyBounded s a m P g hm hP
  obtain ⟨B,hB⟩ := EncodedKEHybrid.Original.Resources.wire_calls_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT
  obtain ⟨bound,hbound⟩ := dimensionalBudget_polynomiallyBounded
    Lw K r k fg cg keyWidth codeWidth responseWidth (fun N => B.eval N) (fun N => primitiveBound.eval N)
    hL hK hr hk hfg hcg hkey hcode hresponse
    ⟨B,fun _ => Nat.le_refl _⟩ ⟨primitiveBound,fun _ => Nat.le_refl _⟩
  refine ⟨bound,fun N p d => ?_⟩
  dsimp only
  intro price hprice keys selector x
  refine ⟨?_,?_,?_⟩
  · intro context j
    exact (sender_sourceSize_le _ _ price (B.eval N) (primitiveBound.eval N)
      (hB N p d) hprice keys selector x context j).trans (hbound N)
  · intro labels
    exact (io_sourceSize_le _ _ price (B.eval N) (primitiveBound.eval N)
      (hB N p d) hprice keys selector labels).trans (hbound N)
  · intro f c j
    exact (receiver_sourceSize_le _ _ price (B.eval N) (primitiveBound.eval N)
      (hB N p d) hprice keys selector x f c j).trans (hbound N)

end OriginalFamily

end NuSeal.EncodedKEHybrid.AdmissionResources

#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.sourceSize
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.sourceSize_le
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.wireBudget
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.callBudget
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.dimensionalBudget
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.sender_sourceSize_le
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.io_sourceSize_le
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.receiver_sourceSize_le
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.preparationBound_polynomiallyBounded
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.dimensionalBudget_polynomiallyBounded
#print axioms NuSeal.EncodedKEHybrid.AdmissionResources.original_family_envelope
