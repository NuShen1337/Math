import Theoretical.Transfer.OriginalAlgorithms
import Theoretical.Compiler.CompiledPublicStatementHonest
import Theoretical.Probability.FiniteVariation

/-! # Exact correctness of the original outer encryption

The actual raw-statement C_KE and concrete padded NAND garbling compiler are
used throughout. Perfect GC iO functionality and the OT record's perfect
correctness prove exact payload recovery. No independent KE correctness or
image-separation hypothesis is supplied. Secrets include the honest Fwd
witness and its matching receiver tapes; an arbitrary M solution is not used.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace NuSeal.OriginalOuterCorrectness
open FiniteRealLaw ConcreteKEExtraction

/-- Supported outcomes suffice for exact expectation identities. -/
theorem expect_eq_on_support {A : Type*} [Fintype A] (μ : FiniteRealLaw A)
    {f g : A → ℝ} (h : ∀ a, 0 < μ.weight a → f a = g a) : μ.expect f = μ.expect g := by
  apply le_antisymm
  · exact μ.expect_mono_on_support (fun a ha => le_of_eq (h a ha))
  · exact μ.expect_mono_on_support (fun a ha => le_of_eq (h a ha).symm)

/-- A coordinatewise constant product has exactly its deterministic vector law. -/
theorem independent_pure {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (values : I → A) : independent (fun i => pure (values i)) = pure values := by
  classical
  apply eq_of_weight_eq
  funext xs
  by_cases h : xs = values
  · subst xs
    simp [independent, FiniteRealLaw.pure]
  · have hi : ∃ i, xs i ≠ values i := not_forall.mp (fun h' => h (funext h'))
    obtain ⟨i, hi⟩ := hi
    simp only [independent, FiniteRealLaw.pure, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N len : Nat)
  {Extra OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype Code]
  {r k fg : Nat}

/-- Execute every actual output bit, then parse the two nested result tags. -/
def executeOption
    (executeBits : Code → GarblingCircuit.Raw (arity g N len) r → (Fin 3 → Bool))
    (code : Code) (input : GarblingCircuit.Raw (arity g N len) r) : Option (Option Bool) :=
  (GarblingCircuit.decodeOutput (executeBits code input)).map KESelectorCircuit.parseOutput

/-- Perfect functionality of the accepted iO primitive on complete NAND output
vectors implies the nested Option interface used by the concrete compiler. -/
theorem option_functionality
    (gcIO : GCExecutable g N len r k fg → FiniteRealLaw Code)
    (executeBits : Code → GarblingCircuit.Raw (arity g N len) r → (Fin 3 → Bool))
    (hcorrect : ∀ program code, 0 < (gcIO program).weight code →
      executeBits code = GarblingCircuit.runBits program) :
    Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO
      (executeOption g N len executeBits) := by
  intro program code hc
  funext input
  rw [executeOption, hcorrect program code hc]
  rfl

variable (outer : TwoMessageOT OuterRT OuterST OuterK Response)
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : GCExecutable g N len r k fg → FiniteRealLaw Code)
  (execute : Code → GarblingCircuit.Raw (arity g N len) r → Option (Option Bool))

/-- Literal actual KE encryption of one payload coordinate. -/
noncomputable def bitLaw («public» : ConcretePublicModel.Public g N Extra OuterK) (b : Bool) :
    FiniteRealLaw (Cipher g N len r Code Response) :=
  KE.encryptionLaw outer imageOT.toOT.first (gcIO ∘ GarblingCircuit.optionCode imageOT.firstCircuit)
    (circuit g N len) «public».2
    (KE.queryKnownInput (ConcretePublicModel.statement g N len «public») (Sum.inl b))

/-- Keep both rejection tags until the final bit decoder. -/
noncomputable def decryptBit (w : CompiledPublicData.Witness g N)
    (receivers : Fin (L g N) → OuterRT) (ct : Cipher g N len r Code Response) : Option Bool :=
  (KE.decrypt outer GarblingCircuit.encodeLabels execute w receivers ct).join

-- Retain the original theorem’s section parameters for downstream API compatibility.
set_option linter.unusedSectionVars false in
/-- Every supported honest GC code and every sender tape recover the encrypted
bit, using the actual raw C_KE graph and matching outer receiver tapes. -/
theorem decryptBit_supported
    (hcorrect : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    («public» : ConcretePublicModel.Public g N Extra OuterK)
    (w : CompiledPublicData.Witness g N) (receivers : Fin (L g N) → OuterRT)
    (hkeys : «public».2 = fun j => outer.first (w j) (receivers j))
    (hw : ConcretePublicModel.verify g N «public» w = true)
    (b : Bool) (mask : Fin (arity g N len) → Bool)
    (tapes : Garbling.Tapes (arity g N len) (KE.ImageTape r)) (code : Code)
    (senders : KE.Calls (L g N) r → OuterST)
    (hc : 0 < (gcIO (GarblingCircuit.optionCode imageOT.firstCircuit
      (.image (circuit g N len) mask (Garbling.honestImages imageOT.toOT.first tapes)))).weight code) :
    decryptBit g N len outer execute w receivers
      (KE.encryptFromGarbling outer «public».2
        (KE.queryKnownInput (ConcretePublicModel.statement g N len «public») (Sum.inl b))
        (code, Garbling.labelPairs mask tapes) senders) = some b := by
  unfold decryptBit
  rw [hkeys]
  have hlabels := KE.recoverLabels_encrypt (Lw := L g N)
    (known := KE.knownCount (K g N len) (L g N)) outer w receivers
    (KE.queryKnownInput (ConcretePublicModel.statement g N len «public») (Sum.inl b))
    (code, Garbling.labelPairs mask tapes) senders
  have h := GarblingCircuit.option_honest_correct imageOT.firstCircuit gcIO execute hcorrect
    (circuit g N len)
    (KE.joinInput w (KE.queryKnownInput (ConcretePublicModel.statement g N len «public») (Sum.inl b)))
    mask tapes code hc
  calc
    _ = (execute code (GarblingCircuit.encodeLabels (Garbling.honestLabels
      (KE.joinInput w (KE.queryKnownInput (ConcretePublicModel.statement g N len «public») (Sum.inl b)))
      mask tapes))).join := congrArg (fun labels =>
        (execute code (GarblingCircuit.encodeLabels labels)).join) hlabels
    _ = (some (GarblingCircuit.evaluateOption (circuit g N len)
      (KE.joinInput w (KE.queryKnownInput (ConcretePublicModel.statement g N len «public») (Sum.inl b))))).join :=
        congrArg Option.join h
    _ = some b := by
      simp only [circuit, GarblingCircuit.keOptionCircuit_hgraph, KE.totalKEFunction_query,
    KE.queryOutput, KE.evaluate_baseline, layout, ConcretePublicModel.statement_verify, hw,
        ↓reduceIte, Option.join, Option.bind_some, id_eq]

/-- Averaging all actual masks, tapes, supported obfuscations and sender coins
preserves perfect bit recovery; no branch is filtered or conditioned away. -/
theorem decryptBit_law
    (hcorrect : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    («public» : ConcretePublicModel.Public g N Extra OuterK)
    (w : CompiledPublicData.Witness g N) (receivers : Fin (L g N) → OuterRT)
    (hkeys : «public».2 = fun j => outer.first (w j) (receivers j))
    (hw : ConcretePublicModel.verify g N «public» w = true) (b : Bool) :
    (bitLaw g N len outer imageOT gcIO «public» b).map
      (decryptBit g N len outer execute w receivers) = pure (some b) := by
  apply eq_of_expect_eq
  intro test
  simp only [bitLaw, KE.encryptionLaw_algorithm, expect_map, expect_joint,
    Garbling.garbleLaw, expect_bind, expect_pure]
  trans (uniform (Fin (arity g N len) → Bool)).expect (fun _ => test (some b))
  · apply expect_congr
    intro mask
    trans (uniform (Garbling.Tapes (arity g N len) (KE.ImageTape r))).expect
      (fun _ => test (some b))
    · apply expect_congr
      intro tapes
      trans (gcIO (GarblingCircuit.optionCode imageOT.firstCircuit
        (.image (circuit g N len) mask (Garbling.honestImages imageOT.toOT.first tapes)))).expect
        (fun _ => test (some b))
      · apply expect_eq_on_support
        intro code hc
        trans ((uniform OuterST).iid (L g N * KE.labelBits r)).expect (fun _ => test (some b))
        · apply expect_congr
          intro senders
          rw [decryptBit_supported g N len outer imageOT gcIO execute hcorrect
            «public» w receivers hkeys hw b mask tapes code senders hc]
        · exact expect_const _ _
      · exact expect_const _ _
    · exact expect_const _ _
  · exact expect_const _ _

/-- Independent actual KE encryption of every payload bit. -/
noncomputable def outerLaw («public» : ConcretePublicModel.Public g N Extra OuterK)
    (payload : OrientedSampler.Payload len) :
    FiniteRealLaw (OrientedSampler.Ciphertext len (Cipher g N len r Code Response)) :=
  independent (fun i => bitLaw g N len outer imageOT gcIO «public» (payload i))

/-- This is exactly the outer ciphertext kernel already used by the concrete
primitive-derived extraction experiment, regardless of adversary decoder. -/
theorem outerLaw_eq_concreteExperiment {Desc : Type*}
    [Fintype Extra] [Fintype Desc] [Fintype OuterK]
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (payloadKernel : ConcretePublicModel.Public g N Extra OuterK → Bool →
      FiniteRealLaw (OrientedSampler.Payload len))
    (decode : ConcretePublicModel.Public g N Extra OuterK → Desc →
      OrientedSampler.Ciphertext len (Cipher g N len r Code Response) → FiniteRealLaw Bool)
    (ctx : ConcretePublicModel.Public g N Extra OuterK × Desc) (payload : OrientedSampler.Payload len) :
    outerLaw g N len outer imageOT gcIO ctx.1 payload =
      (ConcreteKEExtraction.experiment g N len outer imageOT gcIO payloadKernel decode ctx).outerLaw payload := rfl

/-- The vector of decrypted Options retains any malformed/rejected coordinate. -/
noncomputable def decryptVector (w : CompiledPublicData.Witness g N) (receivers : Fin (L g N) → OuterRT)
    (ct : OrientedSampler.Ciphertext len (Cipher g N len r Code Response)) : Fin len → Option Bool :=
  fun i => decryptBit g N len outer execute w receivers (ct i)

/-- Exact full-vector law, so correctness does not accumulate a per-bit error. -/
theorem decryptVector_law
    (hcorrect : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    («public» : ConcretePublicModel.Public g N Extra OuterK)
    (w : CompiledPublicData.Witness g N) (receivers : Fin (L g N) → OuterRT)
    (hkeys : «public».2 = fun j => outer.first (w j) (receivers j))
    (hw : ConcretePublicModel.verify g N «public» w = true) (payload : OrientedSampler.Payload len) :
    (outerLaw g N len outer imageOT gcIO «public» payload).map
      (decryptVector g N len outer execute w receivers) = pure (fun i => some (payload i)) := by
  unfold outerLaw decryptVector
  rw [independent_map]
  simp_rw [decryptBit_law g N len outer imageOT gcIO execute hcorrect «public» w receivers hkeys hw]
  exact independent_pure _

/-- Total collection rejects if any coordinate failed. -/
def collectPayload (bits : Fin len → Option Bool) : Option (OrientedSampler.Payload len) :=
  if ∀ i, (bits i).isSome then some (fun i => (bits i).getD false) else none

@[simp] theorem collectPayload_some (payload : OrientedSampler.Payload len) :
    collectPayload len (fun i => some (payload i)) = some payload := by simp [collectPayload]

noncomputable def decryptPayload (w : CompiledPublicData.Witness g N) (receivers : Fin (L g N) → OuterRT)
    (ct : OrientedSampler.Ciphertext len (Cipher g N len r Code Response)) :
    Option (OrientedSampler.Payload len) :=
  collectPayload len (decryptVector g N len outer execute w receivers ct)

/-- Actual outer encryption/decryption returns the entire payload exactly. -/
theorem decryptPayload_law
    (hcorrect : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    («public» : ConcretePublicModel.Public g N Extra OuterK)
    (w : CompiledPublicData.Witness g N) (receivers : Fin (L g N) → OuterRT)
    (hkeys : «public».2 = fun j => outer.first (w j) (receivers j))
    (hw : ConcretePublicModel.verify g N «public» w = true) (payload : OrientedSampler.Payload len) :
    (outerLaw g N len outer imageOT gcIO «public» payload).map
      (decryptPayload g N len outer execute w receivers) = pure (some payload) := by
  change (outerLaw g N len outer imageOT gcIO «public» payload).map
    (collectPayload len ∘ decryptVector g N len outer execute w receivers) = _
  rw [← map_map, decryptVector_law g N len outer imageOT gcIO execute hcorrect
    «public» w receivers hkeys hw]
  apply eq_of_expect_eq
  intro test
  simp [expect_map]

end NuSeal.OriginalOuterCorrectness

#print axioms NuSeal.OriginalOuterCorrectness.option_functionality
#print axioms NuSeal.OriginalOuterCorrectness.decryptBit_supported
#print axioms NuSeal.OriginalOuterCorrectness.decryptBit_law
#print axioms NuSeal.OriginalOuterCorrectness.decryptVector_law
#print axioms NuSeal.OriginalOuterCorrectness.decryptPayload_law
