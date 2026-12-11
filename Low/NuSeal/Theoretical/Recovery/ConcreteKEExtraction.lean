import Theoretical.Transfer.ConcretePublicModel
import Theoretical.Circuits.CircuitOT
import Theoretical.Circuits.GarblingCircuitKE
import Theoretical.Recovery.PrimitivePublicExtraction

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Actual raw-statement C_KE and NAND garbling feed public extraction

There is no Pad compiler, verifier graph correctness, every-answer extraction,
or KE security hypothesis in this interface. First-message NAND syntax is
part of the accepted image OT primitive's supplied representation.
-/
namespace NuSeal.ConcreteKEExtraction
open FiniteRealLaw
open ConcretePublicModel

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N payloadLength : Nat)

noncomputable def L := CompiledPublicData.length g N
noncomputable def K := CompiledPublicStatement.fixedKappa g N payloadLength
noncomputable def layout := CompiledPublicStatement.fixedLayout g N
noncomputable def arity := L g N + KE.knownCount (K g N payloadLength) (L g N)
noncomputable def cap := KESelectorCircuit.gateCapacity (layout g N) (K g N payloadLength)
abbrev GCExecutable (r k fg : Nat) :=
  GarblingCircuit.Executable (arity g N payloadLength) r k 2 fg (cap g N payloadLength)
abbrev Cipher (r : Nat) (Code Response : Type*) :=
  KE.Ciphertext (L g N) (KE.knownCount (K g N payloadLength) (L g N)) r Code Response

noncomputable def circuit := GarblingCircuit.keOptionCircuit (layout g N) (K g N payloadLength)

variable {Extra Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype Extra] [Fintype Desc] [Fintype OuterST] [Nonempty OuterST]
  [Fintype OuterK] [Fintype Response] [Fintype ImageST] [Nonempty ImageST]
  [Fintype ImageResponse] [Fintype Code] {r k fg : Nat}

variable (outer : TwoMessageOT OuterRT OuterST OuterK Response)
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : GCExecutable g N payloadLength r k fg → FiniteRealLaw Code)
  (payload : Public g N Extra OuterK → Bool → FiniteRealLaw (OrientedSampler.Payload payloadLength))
  (decode : Public g N Extra OuterK → Desc →
    OrientedSampler.Ciphertext payloadLength (Cipher g N payloadLength r Code Response) → FiniteRealLaw Bool)

noncomputable def experiment (ctx : Public g N Extra OuterK × Desc) :
    KernelOrientedSampler.Experiment payloadLength (Cipher g N payloadLength r Code Response) :=
  KE.orientedExperiment (payload ctx.1) outer imageOT.toOT.first
    (gcIO ∘ GarblingCircuit.optionCode imageOT.firstCircuit)
    (circuit g N payloadLength) ctx.1.2 (statement g N payloadLength ctx.1) (decode ctx.1 ctx.2)

noncomputable def probes (ctx : Public g N Extra OuterK × Desc) (j : Fin (L g N)) :
    FiniteRealLaw (Cipher g N payloadLength r Code Response) :=
  KE.encryptionLaw outer imageOT.toOT.first (gcIO ∘ GarblingCircuit.optionCode imageOT.firstCircuit)
    (circuit g N payloadLength) ctx.1.2
    (KE.queryKnownInput (statement g N payloadLength ctx.1) (Sum.inr j))

/-- Admission concerns the complete concrete wrapped test at every fixed
public key/decoder state, after the one common selector has been chosen. -/
def Admission
    (allowedOuter : Test Response → Prop)
    (allowedReceiver : Fin (arity g N payloadLength) → Test (Fin k → Bool) → Prop)
    (allowedIO : Test Code → Prop) : Prop :=
  ∀ p selector d query,
    KE.EndpointAdmissible outer imageOT.toOT.first
      (gcIO ∘ GarblingCircuit.optionCode imageOT.firstCircuit)
      (circuit g N payloadLength) p.2 selector
      (KE.queryKnownInput (statement g N payloadLength p) query)
      ((experiment g N payloadLength outer imageOT gcIO payload decode (p,d)).commonOracle
        (nextPowerOfTwo payloadLength)) allowedOuter allowedReceiver allowedIO

/-- All concrete coding/functionality interfaces are discharged. The remaining
hypotheses are the accepted primitive comparisons and full-test admission. -/
theorem common_endpoints
    (allowedOuter : Test Response → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedReceiver : Fin (arity g N payloadLength) → Test (Fin k → Bool) → Prop)
    (allowedIO : Test Code → Prop)
    (rhoOuter rhoImageSender rhoReceiver deltaIO : ℝ)
    (houter : outer.SenderKernelBound allowedOuter rhoOuter)
    (himageSender : imageOT.toOT.SenderBound allowedImageSender rhoImageSender)
    (hrhoImageSender : rhoImageSender < 1)
    (hdecoder : ∀ choice receiver, allowedImageSender (imageOT.toOT.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (Fin r → Bool)).map (imageOT.toOT.first false))
      ((uniform (Fin r → Bool)).map (imageOT.toOT.first true)))
    (hio : GarblingCircuit.NandIOBound gcIO allowedIO deltaIO)
    (hadmissible : Admission g N payloadLength outer imageOT gcIO payload decode
      allowedOuter allowedReceiver allowedIO) :
    PublicExtraction.CommonEndpoints
      (experiment g N payloadLength outer imageOT gcIO payload decode)
      (probes g N payloadLength outer imageOT gcIO)
      (verify g N (Extra := Extra) (Key := OuterK))
      (KE.endpointLoss (L g N) (KE.knownCount (K g N payloadLength) (L g N)) r
        rhoOuter rhoReceiver deltaIO) := by
  have h := KE.public_common_endpoints_from_primitives outer imageOT.toOT
    GarblingCircuit.evaluateOption GarblingCircuit.parse
    (GarblingCircuit.capacity (arity g N payloadLength) k 2 fg (cap g N payloadLength))
    (GarblingCircuit.optionCompiler imageOT.firstCircuit) (fun c => gcIO c.val)
    payload (fun p => p.2) (statement g N payloadLength) decode (circuit g N payloadLength)
    (KEStatementEncoding.rawR_KE (layout g N))
    (GarblingCircuit.keOptionCircuit_hgraph (layout g N) (K g N payloadLength))
    allowedOuter allowedImageSender allowedReceiver allowedIO
    rhoOuter rhoImageSender rhoReceiver deltaIO houter himageSender hrhoImageSender hdecoder hreceiver
    (GarblingCircuit.nandIO_implies_option_io gcIO allowedIO deltaIO hio) hadmissible
  have hv : (fun p => KEStatementEncoding.rawR_KE (layout g N) (statement g N payloadLength p)) =
      verify g N (Extra := Extra) (Key := OuterK) := by
    funext p w
    exact statement_verify g N payloadLength p w
  rw [hv] at h
  exact h

end NuSeal.ConcreteKEExtraction
