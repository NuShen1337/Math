import Theoretical.Primitives.SenderHybrids
import Theoretical.Primitives.GarblingSecurity
import Theoretical.Primitives.KEEndpoints
import MathlibImports

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

namespace NuSeal
open FiniteRealLaw

namespace KE

/-- The image-role receiver randomness is an actual fixed-width bit string. -/
abbrev ImageTape (rImg : Nat) := Fin rImg → Bool
abbrev Label (rImg : Nat) := Bool × ImageTape rImg

def labelBits (rImg : Nat) : Nat := 1 + rImg

/-- Explicit tag followed by image-receiver randomness. -/
def encodeLabel {rImg : Nat} (label : Label rImg) : Fin (labelBits rImg) → Bool :=
  fun i => Fin.cases label.1 label.2 (Fin.cast (Nat.add_comm 1 rImg) i)

/-- The fixed length is checked by the input type; every bit string parses. -/
def decodeLabel {rImg : Nat} (bits : Fin (labelBits rImg) → Bool) : Label rImg :=
  (bits (Fin.cast (Nat.add_comm rImg 1) 0),
    fun i => bits (Fin.cast (Nat.add_comm rImg 1) i.succ))

@[simp] theorem decode_encode_label {rImg : Nat} (label : Label rImg) :
    decodeLabel (encodeLabel label) = label := by
  rcases label with ⟨tag, tape⟩
  simp [decodeLabel, encodeLabel]

@[simp] theorem encode_decode_label {rImg : Nat} (bits : Fin (labelBits rImg) → Bool) :
    encodeLabel (decodeLabel bits) = bits := by
  funext i
  let j : Fin (rImg + 1) := Fin.cast (Nat.add_comm 1 rImg) i
  have hi : i = Fin.cast (Nat.add_comm rImg 1) j := by simp [j]
  rw [hi]
  induction j using Fin.cases with
  | zero =>
    simp [encodeLabel, decodeLabel]
    apply congrArg bits
    apply Fin.ext
    rfl
  | succ j => simp [encodeLabel, decodeLabel]

/-- The same full graph receives unknown witness inputs followed by known
statement, message and probe inputs. -/
def joinInput {Lw known : Nat} (w : Fin Lw → Bool) (x : Fin known → Bool) :
    Fin (Lw + known) → Bool := Fin.addCases w x

@[simp] theorem joinInput_unknown {Lw known : Nat} (w : Fin Lw → Bool)
    (x : Fin known → Bool) (j : Fin Lw) : joinInput w x (j.castAdd known) = w j :=
  Fin.addCases_left j

@[simp] theorem joinInput_known {Lw known : Nat} (w : Fin Lw → Bool)
    (x : Fin known → Bool) (j : Fin known) : joinInput w x (j.natAdd Lw) = x j :=
  Fin.addCases_right j

/-- Known inputs contain the padded statement, message, and full probe.
This is exactly κ + Lw + 1 bits, with one common layout for every query. -/
def knownCount (kappa Lw : Nat) : Nat := kappa + (Lw + 1)

theorem knownCount_eq (kappa Lw : Nat) : knownCount kappa Lw = kappa + Lw + 1 := by
  simp [knownCount, Nat.add_assoc]

def knownInput {kappa Lw : Nat} (statement : Fin kappa → Bool)
    (message : Bool) (probe : Fin Lw → Bool) : Fin (knownCount kappa Lw) → Bool :=
  Fin.addCases statement (Fin.cons message probe)

def readStatement {kappa Lw : Nat} (x : Fin (knownCount kappa Lw) → Bool) :
    Fin kappa → Bool := fun i => x (i.castAdd (Lw + 1))

def readMessage {kappa Lw : Nat} (x : Fin (knownCount kappa Lw) → Bool) : Bool :=
  x ((0 : Fin (Lw + 1)).natAdd kappa)

def readProbe {kappa Lw : Nat} (x : Fin (knownCount kappa Lw) → Bool) :
    Fin Lw → Bool := fun i => x (i.succ.natAdd kappa)

@[simp] theorem readStatement_knownInput {kappa Lw : Nat} (statement : Fin kappa → Bool)
    (message : Bool) (probe : Fin Lw → Bool) :
    readStatement (knownInput statement message probe) = statement := by
  funext i
  simp [readStatement, knownInput]

@[simp] theorem readMessage_knownInput {kappa Lw : Nat} (statement : Fin kappa → Bool)
    (message : Bool) (probe : Fin Lw → Bool) :
    readMessage (knownInput statement message probe) = message := by
  simp [readMessage, knownInput]

@[simp] theorem readProbe_knownInput {kappa Lw : Nat} (statement : Fin kappa → Bool)
    (message : Bool) (probe : Fin Lw → Bool) :
    readProbe (knownInput statement message probe) = probe := by
  funext i
  simp [readProbe, knownInput]

/-- Total semantics for the single KE graph. The statement is an INPUT,
not baked into a different circuit for each statement or query. -/
def totalKEFunction {kappa Lw : Nat}
    (verify : (Fin kappa → Bool) → (Fin Lw → Bool) → Bool)
    (input : Fin (Lw + knownCount kappa Lw) → Bool) : Option Bool :=
  let x := fun i : Fin (knownCount kappa Lw) => input (i.natAdd Lw)
  evaluate (verify (readStatement x)) (fun j => input (j.castAdd (knownCount kappa Lw)))
    (readMessage x) (readProbe x)

@[simp] theorem totalKEFunction_join {kappa Lw : Nat}
    (verify : (Fin kappa → Bool) → (Fin Lw → Bool) → Bool)
    (w : Fin Lw → Bool) (statement : Fin kappa → Bool) (message : Bool)
    (probe : Fin Lw → Bool) :
    totalKEFunction verify (joinInput w (knownInput statement message probe)) =
      evaluate (verify statement) w message probe := by
  simp [totalKEFunction]

def queryKnownInput {kappa Lw : Nat} (statement : Fin kappa → Bool) :
    Query Lw → (Fin (knownCount kappa Lw) → Bool)
  | Sum.inl message => knownInput statement message (fun _ => false)
  | Sum.inr j => knownInput statement false (unitProbe j)

/-- Ordinary encryption and every probe evaluate precisely the same graph. -/
theorem totalKEFunction_query {kappa Lw : Nat}
    (verify : (Fin kappa → Bool) → (Fin Lw → Bool) → Bool)
    (w : Fin Lw → Bool) (statement : Fin kappa → Bool) (query : Query Lw) :
    totalKEFunction verify (joinInput w (queryKnownInput statement query)) =
      queryOutput (verify statement) w query := by
  cases query <;> simp [queryKnownInput, queryOutput]

abbrev Calls (Lw rImg : Nat) := Fin (Lw * labelBits rImg)

def callCoordinates {Lw rImg : Nat} (i : Calls Lw rImg) :
    Fin Lw × Fin (labelBits rImg) := finProdFinEquiv.symm i

def callIndex {Lw rImg : Nat} (j : Fin Lw) (bit : Fin (labelBits rImg)) :
    Calls Lw rImg := finProdFinEquiv (j, bit)

@[simp] theorem callCoordinates_index {Lw rImg : Nat} (j : Fin Lw)
    (bit : Fin (labelBits rImg)) : callCoordinates (callIndex j bit) = (j, bit) :=
  finProdFinEquiv.symm_apply_apply _

/-- Only obfuscated code, selected known-input labels, and all bit-OT
responses are transmitted. No full label pair or hidden tape is public. -/
abbrev Public (known rImg : Nat) (Code : Type*) := Code × (Fin known → Label rImg)
abbrev Ciphertext (Lw known rImg : Nat) (Code Response : Type*) :=
  Public known rImg Code × (Calls Lw rImg → Response)

def publicPart {Lw known rImg : Nat} {Code : Type*} (x : Fin known → Bool)
    (output : Garbling.Output (Lw + known) (ImageTape rImg) Code) : Public known rImg Code :=
  (output.1, fun i => output.2 (i.natAdd Lw) (x i))

def labelPayload {Lw known rImg : Nat} {Code : Type*}
    (output : Garbling.Output (Lw + known) (ImageTape rImg) Code)
    (i : Calls Lw rImg) (b : Bool) : Bool :=
  encodeLabel (output.2 ((callCoordinates i).1.castAdd known) b) (callCoordinates i).2

section Encryption
variable {Lw known rImg : Nat} {OuterRT OuterST OuterK Response ImageK Circuit Out Code : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype ImageK] [Fintype Code]

/-- Actual §6 encryption, as the shared correlated-context sender experiment.
The outer OT and image OT have distinct types and independently sampled coins. -/
noncomputable def encryptionExperiment
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Fin known → Bool) :
    SenderHybrids.Experiment Lw (Lw * labelBits rImg)
      (Garbling.Output (Lw + known) (ImageTape rImg) Code)
      (Public known rImg Code) OuterRT OuterST OuterK Response where
  ot := outer
  context := Garbling.garbleLaw first obfuscate circuit
  publish := publicPart x
  keys := keys
  keyOf := fun i => (callCoordinates i).1
  payload := labelPayload

noncomputable def encryptionLaw
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Fin known → Bool) :
    FiniteRealLaw (Ciphertext Lw known rImg Code Response) :=
  (encryptionExperiment outer first obfuscate circuit keys x).realLaw

/-- Slot-preserving zero substitution, used identically for every bit of one
label. It requires no hidden label and never depends on the known input. -/
def selectedPayload {rImg : Nat} (choice : Bool) (label : Label rImg)
    (bit : Fin (labelBits rImg)) (slot : Bool) : Bool :=
  if slot = choice then encodeLabel label bit else false

/-- This stochastic postprocessor receives only a selected GC view, the
fixed public keys and one fixed sender selector. In particular it has no
query, message, known-input bits, hidden labels, or garbling tapes. -/
noncomputable def postprocess
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (keys : Fin Lw → OuterK) (selector : Fin Lw → Bool)
    (view : Garbling.View (Lw + known) (ImageTape rImg) Code) :
    FiniteRealLaw (Ciphertext Lw known rImg Code Response) :=
  ((uniform OuterST).iid (Lw * labelBits rImg)).map fun tapes =>
    ((view.1, fun i => view.2 (i.natAdd Lw)), fun i =>
      outer.send (keys (callCoordinates i).1)
        (selectedPayload (selector (callCoordinates i).1)
          (view.2 ((callCoordinates i).1.castAdd known)) (callCoordinates i).2) (tapes i))

/-- One common KE simulator, depending on the semantic output only. -/
noncomputable def simulatorLaw
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (obfuscate : Garbling.Program (Lw + known) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (keys : Fin Lw → OuterK) (selector : Fin Lw → Bool) (value : Out) :
    FiniteRealLaw (Ciphertext Lw known rImg Code Response) :=
  (Garbling.simulatorLaw obfuscate value).bind (postprocess outer keys selector)

/-- The full final ciphertext test, including every fresh sender coin,
pushed inside the GC primitive wrappers. -/
noncomputable def garblingTest
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (keys : Fin Lw → OuterK) (selector : Fin Lw → Bool)
    (test : Test (Ciphertext Lw known rImg Code Response)) :
    Test (Garbling.View (Lw + known) (ImageTape rImg) Code) :=
  fun view => (postprocess outer keys selector view).bind test

end Encryption

/-- Deterministic encryption given the full Garble output and fresh sender
randomness. This is the actual transmitted tuple, with no extra fields. -/
def encryptFromGarbling {Lw known rImg : Nat} {OuterRT OuterST OuterK Response Code : Type*}
    (outer : TwoMessageOT OuterRT OuterST OuterK Response) (keys : Fin Lw → OuterK)
    (x : Fin known → Bool) (output : Garbling.Output (Lw + known) (ImageTape rImg) Code)
    (tapes : Calls Lw rImg → OuterST) : Ciphertext Lw known rImg Code Response :=
  (publicPart x output, fun i =>
    outer.send (keys (callCoordinates i).1) (labelPayload output i) (tapes i))

/-- The actual finite law is exactly independent full garbling and sender
coins followed by the deterministic encryption algorithm above. -/
theorem encryptionLaw_algorithm {Lw known rImg : Nat}
    {OuterRT OuterST OuterK Response ImageK Circuit Out Code : Type*}
    [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype Code]
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Fin known → Bool) :
    encryptionLaw outer first obfuscate circuit keys x =
      ((Garbling.garbleLaw first obfuscate circuit).joint
        (fun _ => (uniform OuterST).iid (Lw * labelBits rImg))).map
        (fun ct => encryptFromGarbling outer keys x ct.1 ct.2) := rfl

def recoverLabels {Lw known rImg : Nat} {OuterRT OuterST OuterK Response Code : Type*}
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (w : Fin Lw → Bool) (receivers : Fin Lw → OuterRT)
    (ciphertext : Ciphertext Lw known rImg Code Response) :
    Garbling.Labels (Lw + known) (ImageTape rImg) :=
  Fin.addCases
    (fun j => decodeLabel (fun bit =>
      outer.decode (w j) (receivers j) (ciphertext.2 (callIndex j bit))))
    ciphertext.1.2

/-- Honest decoding recovers the entire selected label vector for every
full garbling output and EVERY sender tape, with no collision event. -/
theorem recoverLabels_encrypt {Lw known rImg : Nat}
    {OuterRT OuterST OuterK Response Code : Type*}
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (w : Fin Lw → Bool) (receivers : Fin Lw → OuterRT) (x : Fin known → Bool)
    (output : Garbling.Output (Lw + known) (ImageTape rImg) Code)
    (tapes : Calls Lw rImg → OuterST) :
    recoverLabels outer w receivers
      (encryptFromGarbling outer (fun j => outer.first (w j) (receivers j)) x output tapes) =
      (Garbling.selectView (joinInput w x) output).2 := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp [recoverLabels, encryptFromGarbling, labelPayload, outer.correct,
      Garbling.selectView]
  | right j =>
    simp [recoverLabels, encryptFromGarbling, publicPart, Garbling.selectView]

def decrypt {Lw known rImg : Nat} {OuterRT OuterST OuterK Response Code Raw Result : Type*}
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (encodeLabels : Garbling.Labels (Lw + known) (ImageTape rImg) → Raw)
    (execute : Code → Raw → Result) (w : Fin Lw → Bool) (receivers : Fin Lw → OuterRT)
    (ciphertext : Ciphertext Lw known rImg Code Response) : Result :=
  execute ciphertext.1.1 (encodeLabels (recoverLabels outer w receivers ciphertext))

/-- Perfect outer correctness on every honest tape and every supported code.
The explicit raw-label parser and compiler/iO functionality obligations are
the same ones used by the concrete GC construction. -/
theorem decrypt_honest_supported {Lw known rImg : Nat}
    {OuterRT OuterST OuterK Response ImageK Circuit Out Code Raw Executable : Type*}
    [Fintype Code] [DecidableEq ImageK]
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (evaluate : Circuit → (Fin (Lw + known) → Bool) → Out)
    (parse : Raw → Option (Garbling.Labels (Lw + known) (ImageTape rImg)))
    (encodeLabels : Garbling.Labels (Lw + known) (ImageTape rImg) → Raw)
    (hparse : ∀ labels, parse (encodeLabels labels) = some labels)
    (capacity : Nat)
    (compiler : Garbling.PaddedCompiler first evaluate parse Executable capacity)
    (obfuscate : Executable → FiniteRealLaw Code) (execute : Code → Raw → Option Out)
    (hcorrect : Garbling.IOPrimitiveCorrect compiler.run obfuscate execute)
    (circuit : Circuit) (w : Fin Lw → Bool) (receivers : Fin Lw → OuterRT)
    (x : Fin known → Bool) (mask : Fin (Lw + known) → Bool)
    (imageTapes : Garbling.Tapes (Lw + known) (ImageTape rImg)) (code : Code)
    (senderTapes : Calls Lw rImg → OuterST)
    (hsupport : 0 < (obfuscate (compiler.compile
      (.image circuit mask (Garbling.honestImages first imageTapes)))).weight code) :
    decrypt outer encodeLabels execute w receivers
      (encryptFromGarbling outer (fun j => outer.first (w j) (receivers j)) x
        (code, Garbling.labelPairs mask imageTapes) senderTapes) =
      some (evaluate circuit (joinInput w x)) := by
  unfold decrypt
  rw [recoverLabels_encrypt]
  exact Garbling.honest_obfuscated_correct first evaluate parse encodeLabels hparse
    capacity compiler obfuscate execute hcorrect circuit (joinInput w x) mask
    imageTapes code hsupport

end KE

namespace SenderHybrids.Experiment
variable {keysCount calls : Nat} {Context Pub RT ST K V : Type*}
  [Fintype Context] [Fintype Pub] [Fintype ST] [Nonempty ST] [Fintype V]

/-- Original selected slot, with the other slot zeroed, for the KE hybrid. -/
def zeroPayload (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (c : Context) (i : Fin calls) (slot : Bool) : Bool :=
  if slot = choices (E.keyOf i) then E.payload c i slot else false

def zeroHybridPayload (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (stage : Nat) (c : Context) (i : Fin calls) : Bool → Bool :=
  if i.val < stage then E.zeroPayload choices c i else E.payload c i

def zeroEncode (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (stage : Nat) (c : Context) : Fin calls → ST → V :=
  fun i => E.ot.send (E.keys (E.keyOf i)) (E.zeroHybridPayload choices stage c i)

noncomputable def zeroHybridLaw (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (stage : Nat) : FiniteRealLaw (Pub × (Fin calls → V)) :=
  E.context.bind (fun c => (ProductHybrid.law (uniform ST) (E.zeroEncode choices stage c)).map
    (fun responses => (E.publish c, responses)))

noncomputable def zeroedLaw (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) : FiniteRealLaw (Pub × (Fin calls → V)) :=
  (E.context.joint (fun _ => (uniform ST).iid calls)).map (fun ct =>
    (E.publish ct.1, fun i => E.ot.send (E.keys (E.keyOf i))
      (E.zeroPayload choices ct.1 i) (ct.2 i)))

@[simp] theorem zeroHybridLaw_zero (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) : E.zeroHybridLaw choices 0 = E.realLaw := by
  apply eq_of_expect_eq
  intro f
  simp only [zeroHybridLaw, realLaw, expect_bind, expect_map, expect_joint, ProductHybrid.law]
  rfl

@[simp] theorem zeroHybridLaw_finish (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) : E.zeroHybridLaw choices calls = E.zeroedLaw choices := by
  apply eq_of_expect_eq
  intro f
  simp only [zeroHybridLaw, zeroedLaw, expect_bind, expect_map, expect_joint, ProductHybrid.law]
  apply E.context.expect_congr
  intro c
  apply ((uniform ST).iid calls).expect_congr
  intro tapes
  apply congrArg (fun responses => f (E.publish c, responses))
  funext i
  simp [ProductHybrid.vector, zeroEncode, zeroHybridPayload]

noncomputable def zeroChallengeTest (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (c : Context) (j : Fin calls)
    (test : Test (Pub × (Fin calls → V))) : Test V :=
  ProductHybrid.challengeTest (uniform ST) (E.zeroEncode choices j.val c) j
    (fun responses => test (E.publish c, responses))

/-- Strong sender security changes exactly `calls` hidden slots to zero,
while preserving the common selector and all actual public correlations. -/
theorem zero_sender_bound (E : Experiment keysCount calls Context Pub RT ST K V)
    (choices : Fin keysCount → Bool) (test : Test (Pub × (Fin calls → V)))
    (allowed : Test V → Prop) (rho : ℝ)
    (hchoices : ∀ key, ∀ p p' : Bool → Bool, p (choices key) = p' (choices key) →
      KernelComparison allowed rho (E.ot.senderLaw (E.keys key) p)
        (E.ot.senderLaw (E.keys key) p'))
    (hadmissible : ∀ c j, allowed (E.zeroChallengeTest choices c j test)) :
    |E.realLaw.kernelAcceptance test - (E.zeroedLaw choices).kernelAcceptance test| ≤
      (calls : ℝ) * rho := by
  have hlocal : ∀ (c : Context) (j i : Fin calls), i ≠ j →
      E.zeroEncode choices j.val c i = E.zeroEncode choices (j.val + 1) c i := by
    intro c j i h
    have hij : i.val ≠ j.val := fun heq => h (Fin.ext heq)
    have hlt : (i.val < j.val) = (i.val < j.val + 1) := propext (by omega)
    simp only [zeroEncode, zeroHybridPayload, hlt]
  have hpoint : ∀ c : Context,
      |(ProductHybrid.law (uniform ST) (E.zeroEncode choices calls c)).kernelAcceptance
          (fun responses => test (E.publish c, responses)) -
        (ProductHybrid.law (uniform ST) (E.zeroEncode choices 0 c)).kernelAcceptance
          (fun responses => test (E.publish c, responses))| ≤ (calls : ℝ) * rho := by
    intro c
    have hs := ProductHybrid.composition (uniform ST) (fun stage => E.zeroEncode choices stage c)
      (fun responses => test (E.publish c, responses)) (fun _ => allowed) (fun _ => rho)
      (hlocal c) (fun j => ?_) (hadmissible c)
    · simpa using hs
    · change KernelComparison allowed rho
        (E.ot.senderLaw (E.keys (E.keyOf j)) (E.zeroHybridPayload choices j.val c j))
        (E.ot.senderLaw (E.keys (E.keyOf j)) (E.zeroHybridPayload choices (j.val + 1) c j))
      apply hchoices
      simp [zeroHybridPayload, zeroPayload]
  have hm := E.context.expect_abs_sub_le_const
    (fun c => (ProductHybrid.law (uniform ST) (E.zeroEncode choices calls c)).kernelAcceptance
      (fun responses => test (E.publish c, responses)))
    (fun c => (ProductHybrid.law (uniform ST) (E.zeroEncode choices 0 c)).kernelAcceptance
      (fun responses => test (E.publish c, responses))) ((calls : ℝ) * rho) hpoint
  have hexpand : ∀ stage,
      (E.zeroHybridLaw choices stage).kernelAcceptance test = E.context.expect (fun c =>
        (ProductHybrid.law (uniform ST) (E.zeroEncode choices stage c)).kernelAcceptance
          (fun responses => test (E.publish c, responses))) := by
    intro stage
    simp only [zeroHybridLaw, kernelAcceptance_eq, expect_bind, expect_map]
  rw [← hexpand calls, ← hexpand 0, zeroHybridLaw_finish, zeroHybridLaw_zero] at hm
  simpa only [abs_sub_comm] using hm

end SenderHybrids.Experiment

namespace KE
variable {Lw known rImg : Nat} {OuterRT OuterST OuterK Response ImageK Circuit Out Code : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype ImageK] [Fintype Code]

omit [Fintype ImageK] in
/-- Exact full-distribution normalization of the sender-hybrid endpoint.
The only remaining GC information is its selected view. -/
theorem zeroed_encryption_eq_selected
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Fin known → Bool)
    (selector : Fin Lw → Bool) :
    (encryptionExperiment outer first obfuscate circuit keys x).zeroedLaw selector =
      (Garbling.realLaw first obfuscate circuit (joinInput selector x)).bind
        (postprocess outer keys selector) := by
  rw [← Garbling.garble_selected_eq_real, FiniteRealLaw.bind_map]
  apply eq_of_expect_eq
  intro f
  simp only [SenderHybrids.Experiment.zeroedLaw, expect_map, expect_joint, expect_bind,
    encryptionExperiment, postprocess]
  apply expect_congr
  intro output
  apply expect_congr
  intro tapes
  congr 1
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext i
      simp [publicPart, Garbling.selectView]
  · funext i
    dsimp only [Prod.snd]
    apply congrArg (fun payload => outer.send (keys (callCoordinates i).1) payload (tapes i))
    funext slot
    simp only [SenderHybrids.Experiment.zeroPayload,
      selectedPayload, Garbling.selectView, joinInput_unknown, labelPayload]
    split <;> simp_all

end KE
end NuSeal
