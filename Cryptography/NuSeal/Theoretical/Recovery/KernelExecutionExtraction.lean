import Theoretical.Transfer.KernelExecutionCore
import Theoretical.Recovery.PublicExtraction
import Theoretical.Encryption.WrapperResourcesSchedule

set_option backward.isDefEq.respectTransparency false

/-!
# Named-call programs for the actual public extractor

The instruction set below is closed: it contains the operations used by the
original sampler, and no constructor accepts an arbitrary probability law.
The interpretation is relative to the supplied primitive implementations.
It is not a claim that every finite law has a polynomial-time realization.
In particular, payload production, KE encryption, fresh quantum decoding,
count arithmetic, and public verification remain actual named subroutines.
-/
namespace NuSeal.KernelExecution
open FiniteRealLaw
open KernelExecutionCore
open OrientedSampler (Payload Ciphertext)
open OrientedSampler.Experiment (orient slotBit fairBit)
open scoped BigOperators

/-- The named algorithmic operations, not arbitrary one-step kernels. -/
inductive Call (Pub Desc Cipher : Type) (payloadLength witnessLength : Nat) : Type → Type
  | prepare (publicKey : Pub) : Call Pub Desc Cipher payloadLength witnessLength Desc
  | payload (context : Pub × Desc) (bit : Bool) :
      Call Pub Desc Cipher payloadLength witnessLength (Payload payloadLength)
  | encrypt (context : Pub × Desc) (query : KE.Query witnessLength) :
      Call Pub Desc Cipher payloadLength witnessLength Cipher
  | decode (context : Pub × Desc) (ciphertext : Ciphertext payloadLength Cipher) :
      Call Pub Desc Cipher payloadLength witnessLength Bool
  | menu (size : Nat) [NeZero size] :
      Call Pub Desc Cipher payloadLength witnessLength (Fin size)
  | fair : Call Pub Desc Cipher payloadLength witnessLength Bool
  | orientation {size : Nat} (left right : Payload payloadLength) (slot : Fin size)
      (decoded coin : Bool) : Call Pub Desc Cipher payloadLength witnessLength Bool
  | count {samples : Nat} (values : Fin (witnessLength + 2) → Fin samples → Bool) :
      Call Pub Desc Cipher payloadLength witnessLength (Fin witnessLength → Bool)
  | verify (publicKey : Pub) (witness : Fin witnessLength → Bool) :
      Call Pub Desc Cipher payloadLength witnessLength Bool

/-- Primitive names used in exact call counts. Encryption is the same operation
for either ordinary baseline and every witness probe. -/
inductive Tag where
  | prepare | payload | encrypt | decode | menu | fair | orientation | count | verify
  deriving DecidableEq, Fintype

variable {Pub Desc Cipher : Type} [finitePublicKeys : Fintype Pub] [fDesc : Fintype Desc] [fCipher : Fintype Cipher]
  {payloadLength witnessLength : Nat}

def Call.tag {A : Type} (op : Call Pub Desc Cipher payloadLength witnessLength A) : Tag := by
  cases op with
  | prepare => exact .prepare
  | payload => exact .payload
  | encrypt => exact .encrypt
  | decode => exact .decode
  | menu => exact .menu
  | fair => exact .fair
  | orientation => exact .orientation
  | count => exact .count
  | verify => exact .verify

/-- These are exactly the existing primitive laws and deterministic routines.
A machine implementation and clock certificate is a separate obligation. -/
structure Primitives (Pub Desc Cipher : Type) [Fintype Desc] [Fintype Cipher]
    (payloadLength witnessLength : Nat) where
  H : Pub → FiniteRealLaw Desc
  experiment : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher
  probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher
  verify : Pub → (Fin witnessLength → Bool) → Bool

/-- Changing a finite enumeration does not change any probability weight. -/
noncomputable def transportLaw {A : Type} {i j : Fintype A}
    (law : @FiniteRealLaw A i) : @FiniteRealLaw A j := by
  cases Subsingleton.elim i j
  exact law

@[simp] theorem transportLaw_self {A : Type} [Fintype A] (law : FiniteRealLaw A) :
    transportLaw law = law := rfl

noncomputable def Primitives.law
    (P : Primitives Pub Desc Cipher payloadLength witnessLength)
    {A : Type} [Fintype A] (op : Call Pub Desc Cipher payloadLength witnessLength A) : FiniteRealLaw A := by
  let H : Pub → @FiniteRealLaw Desc fDesc := P.H
  let enc : Pub × Desc → KE.Query witnessLength → @FiniteRealLaw Cipher fCipher :=
    fun context => (P.experiment context).queryChallenge (P.probes context)
  cases op with
  | prepare p => exact transportLaw (H p)
  | payload context bit => exact transportLaw ((P.experiment context).payload bit)
  | encrypt context query => exact transportLaw (enc context query)
  | decode context ciphertext => exact transportLaw ((P.experiment context).decode ciphertext)
  | menu size => exact uniform (Fin size)
  | fair => exact transportLaw fairBit
  | orientation left right slot decoded coin => exact pure (orient (slotBit left slot) (slotBit right slot) decoded coin)
  | count values => exact pure (countExtractor values)
  | verify p w => exact pure (P.verify p w)


/-- The inserted coordinate is a pure value. It executes no encryption call. -/
def oracleCipherProgram (context : Pub × Desc)
    {size : Nat} (left right : Payload payloadLength) (slot : Fin size) (challenge : Cipher) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) (Ciphertext payloadLength Cipher) :=
  .independent (fun i : Fin payloadLength =>
    if i.val = slot.val then .pure challenge
    else .call (.encrypt context (.inl (if i.val < slot.val then right i else left i))))

def oracleProgram (context : Pub × Desc)
    {size : Nat} (left right : Payload payloadLength) (slot : Fin size) (challenge : Cipher) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) Bool :=
  .bind (oracleCipherProgram context left right slot challenge) (fun ciphertext =>
    .bind (.call (.decode context ciphertext)) (fun decoded =>
      .bind (.call .fair) (fun coin =>
        .call (.orientation left right slot decoded coin))))

/-- Both noisy payloads are sampled afresh for each oracle invocation. -/
def commonOracleProgram (context : Pub × Desc) (size : Nat) [NeZero size] (challenge : Cipher) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) Bool :=
  .bind (.call (.payload context false)) (fun left =>
    .bind (.call (.payload context true)) (fun right =>
      .bind (.call (.menu size)) (fun slot =>
        oracleProgram context left right slot challenge)))

/-- One actual challenge encryption, then the same external-ciphertext oracle
for every baseline and witness query. No proof-only coupling is executed. -/
def queryProgram (context : Pub × Desc) (size : Nat) [NeZero size]
    (query : KE.Query witnessLength) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) Bool :=
  .bind (.call (.encrypt context query)) (commonOracleProgram context size)

/-- A finite independent loop within each query, and an independent outer
loop over the two baselines and all witness probes, after fixing (P,d). -/
def batchProgram (context : Pub × Desc) (samples : Nat) :
    Program (Call Pub Desc Cipher payloadLength witnessLength)
      (Fin (witnessLength + 2) → Fin samples → Bool) :=
  .independent (fun i => .independent (fun _ : Fin samples =>
    queryProgram context (nextPowerOfTwo payloadLength) (indexedKEQuery i)))

def runProgram (context : Pub × Desc) (a0 : ℚ) (kappa : Nat) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) (Fin witnessLength → Bool) :=
  .bind (batchProgram context (PublicExtraction.samplesPerQuery payloadLength witnessLength a0 kappa))
    (fun values => .call (.count values))

/-- H is outside every sampling loop and occurs exactly once. -/
def extractionProgram (publicKey : Pub) (a0 : ℚ) (kappa : Nat) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) (Fin witnessLength → Bool) :=
  .bind (.call (.prepare publicKey)) (fun description => runProgram (publicKey, description) a0 kappa)

def testProgram (publicKey : Pub) (a0 : ℚ) (kappa : Nat) :
    Program (Call Pub Desc Cipher payloadLength witnessLength) Bool :=
  .bind (extractionProgram publicKey a0 kappa) (fun witness => .call (.verify publicKey witness))

variable (P : Primitives Pub Desc Cipher payloadLength witnessLength)

omit finitePublicKeys in
theorem eval_oracleCipherProgram (context : Pub × Desc)
    {size : Nat} (left right : Payload payloadLength) (slot : Fin size) (challenge : Cipher) :
    (oracleCipherProgram (witnessLength := witnessLength) context left right slot challenge).eval P.law =
      (P.experiment context).oracleCipherLaw left right slot challenge := by
  simp only [oracleCipherProgram, Program.eval_independent,
    KernelOrientedSampler.Experiment.oracleCipherLaw]
  congr 1
  funext i
  split <;> simp [Program.eval, Primitives.law, transportLaw_self, KernelOrientedSampler.Experiment.queryChallenge]

omit finitePublicKeys in
theorem eval_oracleProgram
    [Fintype Pub] (context : Pub × Desc)
    {size : Nat} (left right : Payload payloadLength) (slot : Fin size) (challenge : Cipher) :
    (oracleProgram (witnessLength := witnessLength) context left right slot challenge).eval P.law =
      (P.experiment context).oracleLaw left right slot challenge := by
  simp only [oracleProgram, Program.eval_bind, Program.eval_call, eval_oracleCipherProgram,
    Primitives.law, transportLaw_self, KernelOrientedSampler.Experiment.oracleLaw]
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_map, expect_pure]

theorem eval_commonOracleProgram (context : Pub × Desc) (size : Nat) [NeZero size] (challenge : Cipher) :
    (commonOracleProgram (witnessLength := witnessLength) context size challenge).eval P.law =
      (P.experiment context).commonOracle size challenge := by
  simp only [commonOracleProgram, Program.eval_bind, Program.eval_call, Primitives.law, transportLaw_self,
    eval_oracleProgram, KernelOrientedSampler.Experiment.commonOracle,
    KernelOrientedSampler.Experiment.payloadPairs]
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_joint]

theorem eval_queryProgram (context : Pub × Desc) (size : Nat) [NeZero size]
    (query : KE.Query witnessLength) :
    (queryProgram context size query).eval P.law =
      (P.experiment context).queryLaw size (P.probes context) query := by
  simp only [queryProgram, Program.eval_bind, Program.eval_call, Primitives.law, transportLaw_self,
    eval_commonOracleProgram, KernelOrientedSampler.Experiment.queryLaw]

/-- Equality of the whole sample table law, not only of each coordinate mean. -/
theorem eval_batchProgram (context : Pub × Desc) (samples : Nat) :
    (batchProgram (payloadLength := payloadLength) (witnessLength := witnessLength) context samples).eval P.law =
      fixedKeySamples (fun i => (P.experiment context).queryLaw (nextPowerOfTwo payloadLength)
        (P.probes context) (indexedKEQuery i)) samples := by
  simp only [batchProgram, Program.eval_independent, eval_queryProgram, fixedKeySamples, iid]

theorem eval_runProgram (context : Pub × Desc) (a0 : ℚ) (kappa : Nat) :
    (runProgram (payloadLength := payloadLength) (witnessLength := witnessLength) context a0 kappa).eval P.law =
      PublicExtraction.run P.experiment P.probes a0 kappa context := by
  simp only [runProgram, Program.eval_bind, eval_batchProgram, Program.eval_call, Primitives.law,
    PublicExtraction.run]
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_pure, expect_map]

/-- Distribution-preserving refinement of the actual H-once extractor. -/
theorem eval_extractionProgram (publicKey : Pub) (a0 : ℚ) (kappa : Nat) :
    (extractionProgram (payloadLength := payloadLength) (witnessLength := witnessLength) publicKey a0 kappa).eval P.law =
      PublicExtraction.extraction P.H P.experiment P.probes a0 kappa publicKey := by
  simp only [extractionProgram, Program.eval_bind, Program.eval_call, Primitives.law, transportLaw_self,
    eval_runProgram, PublicExtraction.extraction]

/-- The verified Boolean output is exactly the test used by the security hybrids. -/
theorem eval_testProgram (publicKey : Pub) (a0 : ℚ) (kappa : Nat) :
    (testProgram (payloadLength := payloadLength) (witnessLength := witnessLength) publicKey a0 kappa).eval P.law =
      PublicExtraction.test P.H P.experiment P.probes P.verify a0 kappa publicKey := by
  simp only [testProgram, Program.eval_bind, eval_extractionProgram, Program.eval_call,
    Primitives.law, PublicExtraction.test]
  apply eq_of_expect_eq
  intro f
  simp only [expect_bind, expect_pure, expect_map]

/-- Conditional per-query IID is derived from the actual program's product
semantics. It is asserted only after fixing the complete context. -/
theorem batchProgram_query_iid (context : Pub × Desc) (samples : Nat)
    (query : Fin (witnessLength + 2)) :
    ((batchProgram (payloadLength := payloadLength) (witnessLength := witnessLength) context samples).eval P.law).map
      (fun values => values query) =
      ((P.experiment context).queryLaw (nextPowerOfTwo payloadLength)
        (P.probes context) (indexedKEQuery query)).iid samples := by
  rw [eval_batchProgram]
  exact independent_coordinate_map _ query

/-- Every query/sample event factors, conditional on the fixed public key and
single decoder description. No unconditional independence is claimed. -/
theorem batchProgram_factorization (context : Pub × Desc) (samples : Nat)
    (events : Fin (witnessLength + 2) → Fin samples → Bool → Prop) :
    ((batchProgram (payloadLength := payloadLength) (witnessLength := witnessLength) context samples).eval P.law).prob
      (fun values => ∀ i j, events i j (values i j)) =
      ∏ i, ∏ j, ((P.experiment context).queryLaw (nextPowerOfTwo payloadLength)
        (P.probes context) (indexedKEQuery i)).prob (events i j) := by
  rw [eval_batchProgram]
  unfold fixedKeySamples
  rw [prob_independent_all _ (fun i (xs : Fin samples → Bool) => ∀ j, events i j (xs j))]
  apply Finset.prod_congr rfl
  intro i _
  exact prob_independent_all _ _

/-- The actual weighted execution transcript law has precisely the original
public extraction output marginal, including every primitive failure outcome. -/
theorem execution_extraction_outputLaw (publicKey : Pub) (a0 : ℚ) (kappa : Nat) :
    (Program.execute P.law Call.tag
      (extractionProgram (payloadLength := payloadLength) (witnessLength := witnessLength)
        publicKey a0 kappa)).outputLaw =
      PublicExtraction.extraction P.H P.experiment P.probes a0 kappa publicKey := by
  rw [Program.execute_outputLaw, eval_extractionProgram]

/-- Distribution-preserving operational refinement of the final Boolean test. -/
theorem execution_test_outputLaw (publicKey : Pub) (a0 : ℚ) (kappa : Nat) :
    (Program.execute P.law Call.tag
      (testProgram (payloadLength := payloadLength) (witnessLength := witnessLength)
        publicKey a0 kappa)).outputLaw =
      PublicExtraction.test P.H P.experiment P.probes P.verify a0 kappa publicKey := by
  rw [Program.execute_outputLaw, eval_testProgram]

end NuSeal.KernelExecution
