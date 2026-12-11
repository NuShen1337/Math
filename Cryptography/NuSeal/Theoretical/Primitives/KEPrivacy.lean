import Theoretical.Primitives.KEConstruction

namespace NuSeal
open FiniteRealLaw

namespace KE

/-- The sender and garbler roles have separate primitive losses. In
particular image sender security is used only to separate image supports. -/
def endpointLoss (Lw known rImg : Nat) (rhoOuter rhoReceiver deltaIO : ℝ) : ℝ :=
  (Lw : ℝ) * (labelBits rImg : ℝ) * rhoOuter +
    ((Lw + known : Nat) : ℝ) * rhoReceiver + deltaIO

section Privacy
variable {Lw known rImg : Nat}
  {OuterRT OuterST OuterK Response ImageST ImageK ImageResponse Circuit Out Code Raw Executable : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response]
  [Fintype ImageST] [Nonempty ImageST] [Fintype ImageK] [Fintype ImageResponse]
  [Fintype Code] [DecidableEq ImageK]

/-- All actual full wrappers must fit the accepted primitive resource
classes. These are explicit computational/serialization obligations, not
KE-security or endpoint-comparison hypotheses. -/
structure EndpointAdmissible
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK)
    (selector : Fin Lw → Bool) (x : Fin known → Bool)
    (test : Test (Ciphertext Lw known rImg Code Response))
    (allowedOuter : Test Response → Prop)
    (allowedReceiver : Fin (Lw + known) → Test ImageK → Prop)
    (allowedIO : Test Code → Prop) : Prop where
  sender : ∀ context j, allowedOuter
    ((encryptionExperiment outer first obfuscate circuit keys x).zeroChallengeTest
      selector context j test)
  receiver : ∀ j, allowedReceiver j
    (ProductHybrid.challengeTest (uniform (ImageTape rImg))
      (Garbling.hiddenEncoder first j.val) j
      (Garbling.receiverTest first obfuscate circuit (joinInput selector x)
        (garblingTest outer keys selector test)))
  io : ∀ mask selected, allowedIO
    (Garbling.codeTest
      (Garbling.selectedLabels (xorMask (joinInput selector x) mask) selected)
      (garblingTest outer keys selector test))

/-- Actual ciphertext endpoint simulation, derived from the outer sender
hybrid, image-role OT, and one equal-function/equal-size iO comparison.
There is no KE assumption or GC privacy assumption in this statement. -/
theorem endpoint_from_primitives
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (imageOT : TwoMessageOT (ImageTape rImg) ImageST ImageK ImageResponse)
    (evaluate : Circuit → (Fin (Lw + known) → Bool) → Out)
    (parse : Raw → Option (Garbling.Labels (Lw + known) (ImageTape rImg)))
    (capacity : Nat)
    (compiler : Garbling.PaddedCompiler imageOT.first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowedOuter : Test Response → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedReceiver : Fin (Lw + known) → Test ImageK → Prop)
    (allowedIO : Test Code → Prop)
    (rhoOuter rhoImageSender rhoReceiver deltaIO : ℝ)
    (himageSender : imageOT.SenderBound allowedImageSender rhoImageSender)
    (hrhoImageSender : rhoImageSender < 1)
    (hdecoder : ∀ choice receiver, allowedImageSender (imageOT.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (ImageTape rImg)).map (imageOT.first false))
      ((uniform (ImageTape rImg)).map (imageOT.first true)))
    (hio : Garbling.IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO deltaIO)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (selector : Fin Lw → Bool)
    (hchoices : ∀ key, ∀ p p' : Bool → Bool, p (selector key) = p' (selector key) →
      KernelComparison allowedOuter rhoOuter (outer.senderLaw (keys key) p)
        (outer.senderLaw (keys key) p'))
    (x : Fin known → Bool) (test : Test (Ciphertext Lw known rImg Code Response))
    (hadmissible : EndpointAdmissible outer imageOT.first (obfuscate ∘ compiler.compile)
      circuit keys selector x test allowedOuter allowedReceiver allowedIO) :
    |(encryptionLaw outer imageOT.first (obfuscate ∘ compiler.compile) circuit keys x).kernelAcceptance test -
      (simulatorLaw outer (obfuscate ∘ compiler.compile) keys selector
        (evaluate circuit (joinInput selector x))).kernelAcceptance test| ≤
      endpointLoss Lw known rImg rhoOuter rhoReceiver deltaIO := by
  have hsender := (encryptionExperiment outer imageOT.first
    (obfuscate ∘ compiler.compile) circuit keys x).zero_sender_bound
      selector test allowedOuter rhoOuter hchoices hadmissible.sender
  rw [zeroed_encryption_eq_selected, kernelAcceptance_bind] at hsender
  have hgc := Garbling.privacy_from_ot imageOT evaluate parse capacity compiler obfuscate
    allowedImageSender allowedReceiver allowedIO rhoImageSender rhoReceiver deltaIO
    himageSender hrhoImageSender hdecoder hreceiver hio circuit (joinInput selector x)
    (garblingTest outer keys selector test) hadmissible.receiver hadmissible.io
  rw [simulatorLaw, kernelAcceptance_bind]
  change |(encryptionLaw outer imageOT.first (obfuscate ∘ compiler.compile) circuit keys x).kernelAcceptance test -
    (Garbling.simulatorLaw (obfuscate ∘ compiler.compile)
      (evaluate circuit (joinInput selector x))).kernelAcceptance
      (garblingTest outer keys selector test)| ≤ _
  calc
    _ ≤ |(encryptionLaw outer imageOT.first (obfuscate ∘ compiler.compile) circuit keys x).kernelAcceptance test -
      (Garbling.realLaw imageOT.first (obfuscate ∘ compiler.compile)
        circuit (joinInput selector x)).kernelAcceptance (garblingTest outer keys selector test)| +
      |(Garbling.realLaw imageOT.first (obfuscate ∘ compiler.compile)
        circuit (joinInput selector x)).kernelAcceptance (garblingTest outer keys selector test) -
      (Garbling.simulatorLaw (obfuscate ∘ compiler.compile)
        (evaluate circuit (joinInput selector x))).kernelAcceptance
          (garblingTest outer keys selector test)| := abs_sub_le _ _ _
    _ ≤ ((Lw * labelBits rImg : Nat) : ℝ) * rhoOuter +
        (((Lw + known : Nat) : ℝ) * rhoReceiver + deltaIO) := add_le_add hsender hgc
    _ = endpointLoss Lw known rImg rhoOuter rhoReceiver deltaIO := by
      simp only [endpointLoss, Nat.cast_mul]
      ring

/-- The selector is chosen once from the fixed first messages, BEFORE
quantifying the circuit, every known input/query, and every full final test.
Only explicit admissibility obligations remain at those quantifiers. -/
theorem exists_common_endpoint_selector
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (imageOT : TwoMessageOT (ImageTape rImg) ImageST ImageK ImageResponse)
    (evaluate : Circuit → (Fin (Lw + known) → Bool) → Out)
    (parse : Raw → Option (Garbling.Labels (Lw + known) (ImageTape rImg)))
    (capacity : Nat)
    (compiler : Garbling.PaddedCompiler imageOT.first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowedOuter : Test Response → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedReceiver : Fin (Lw + known) → Test ImageK → Prop)
    (allowedIO : Test Code → Prop)
    (rhoOuter rhoImageSender rhoReceiver deltaIO : ℝ)
    (houter : outer.SenderKernelBound allowedOuter rhoOuter)
    (himageSender : imageOT.SenderBound allowedImageSender rhoImageSender)
    (hrhoImageSender : rhoImageSender < 1)
    (hdecoder : ∀ choice receiver, allowedImageSender (imageOT.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (ImageTape rImg)).map (imageOT.first false))
      ((uniform (ImageTape rImg)).map (imageOT.first true)))
    (hio : Garbling.IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO deltaIO)
    (keys : Fin Lw → OuterK) :
    ∃ selector : Fin Lw → Bool, ∀ (circuit : Circuit) (x : Fin known → Bool)
      (test : Test (Ciphertext Lw known rImg Code Response)),
      EndpointAdmissible outer imageOT.first (obfuscate ∘ compiler.compile)
        circuit keys selector x test allowedOuter allowedReceiver allowedIO →
      |(encryptionLaw outer imageOT.first (obfuscate ∘ compiler.compile) circuit keys x).kernelAcceptance test -
        (simulatorLaw outer (obfuscate ∘ compiler.compile) keys selector
          (evaluate circuit (joinInput selector x))).kernelAcceptance test| ≤
        endpointLoss Lw known rImg rhoOuter rhoReceiver deltaIO := by
  obtain ⟨selector, hchoices⟩ := outer.exists_common_sender_kernel_choices
    allowedOuter rhoOuter houter keys
  refine ⟨selector, ?_⟩
  intro circuit x test hadmissible
  exact endpoint_from_primitives outer imageOT evaluate parse capacity compiler obfuscate
    allowedOuter allowedImageSender allowedReceiver allowedIO rhoOuter rhoImageSender
    rhoReceiver deltaIO himageSender hrhoImageSender hdecoder hreceiver hio circuit keys
    selector hchoices x test hadmissible

end Privacy
/-- Original baseline/probe interface, with one fixed graph and a selector
chosen before all of its actual queries and adversarial tests. `hgraph` is
only the semantic correctness certificate of the supplied executable graph. -/
theorem exists_common_query_endpoints {Lw kappa rImg : Nat}
    {OuterRT OuterST OuterK Response ImageST ImageK ImageResponse Circuit Code Raw Executable : Type*}
    [Fintype OuterST] [Nonempty OuterST] [Fintype Response]
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageK] [Fintype ImageResponse]
    [Fintype Code] [DecidableEq ImageK]
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (imageOT : TwoMessageOT (ImageTape rImg) ImageST ImageK ImageResponse)
    (evaluate : Circuit → (Fin (Lw + knownCount kappa Lw) → Bool) → Option Bool)
    (parse : Raw → Option (Garbling.Labels (Lw + knownCount kappa Lw) (ImageTape rImg)))
    (capacity : Nat)
    (compiler : Garbling.PaddedCompiler imageOT.first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowedOuter : Test Response → Prop)
    (allowedImageSender : (ImageResponse → Bool) → Prop)
    (allowedReceiver : Fin (Lw + knownCount kappa Lw) → Test ImageK → Prop)
    (allowedIO : Test Code → Prop)
    (rhoOuter rhoImageSender rhoReceiver deltaIO : ℝ)
    (houter : outer.SenderKernelBound allowedOuter rhoOuter)
    (himageSender : imageOT.SenderBound allowedImageSender rhoImageSender)
    (hrhoImageSender : rhoImageSender < 1)
    (hdecoder : ∀ choice receiver, allowedImageSender (imageOT.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (ImageTape rImg)).map (imageOT.first false))
      ((uniform (ImageTape rImg)).map (imageOT.first true)))
    (hio : Garbling.IOPrimitiveBound compiler.run compiler.size obfuscate allowedIO deltaIO)
    (keys : Fin Lw → OuterK) (circuit : Circuit)
    (verify : (Fin kappa → Bool) → (Fin Lw → Bool) → Bool)
    (hgraph : evaluate circuit = totalKEFunction verify) :
    ∃ selector : Fin Lw → Bool, ∀ (statement : Fin kappa → Bool)
      (test : Test (Ciphertext Lw (knownCount kappa Lw) rImg Code Response)),
      (∀ query, EndpointAdmissible outer imageOT.first (obfuscate ∘ compiler.compile)
        circuit keys selector (queryKnownInput statement query) test
        allowedOuter allowedReceiver allowedIO) →
      ∀ query,
        |(encryptionLaw outer imageOT.first (obfuscate ∘ compiler.compile) circuit keys
            (queryKnownInput statement query)).kernelAcceptance test -
          (simulatorLaw outer (obfuscate ∘ compiler.compile) keys selector
            (queryOutput (verify statement) selector query)).kernelAcceptance test| ≤
          endpointLoss Lw (knownCount kappa Lw) rImg rhoOuter rhoReceiver deltaIO := by
  obtain ⟨selector, hselector⟩ := exists_common_endpoint_selector outer imageOT evaluate parse
    capacity compiler obfuscate allowedOuter allowedImageSender allowedReceiver allowedIO
    rhoOuter rhoImageSender rhoReceiver deltaIO houter himageSender hrhoImageSender
    hdecoder hreceiver hio keys
  refine ⟨selector, ?_⟩
  intro statement test hadmissible query
  have h := hselector circuit (queryKnownInput statement query) test (hadmissible query)
  simpa only [hgraph, totalKEFunction_query] using h

end KE
end NuSeal
