import Theoretical.Encryption.InnerMatrixSchemeNoise
import Theoretical.Primitives.KEStatementEncoding

/-! # Exact fixed-width inner payload and independent odd repetition

The payload is the literal list of all c1 residues followed by c2, each in bq
little-endian bits. Parsing rejects noncanonical residues. All laws below are
pushforwards of the real finite encryption tapes, retaining their actual noise.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

def Config.Fits (c : Config) : Prop := c.q ≤ 2 ^ c.bq

theorem ofCompiler_fits (p : Compiler.Parameters) : (Config.ofCompiler p).Fits :=
  Nat.le_of_lt (Compiler.parameter_q_dyadic p)

abbrev Payload (c : Config) := Fin c.payloadLength → Bool

def ciphertextFields (c : Config) (ct : Ciphertext c) : Fin (c.m + c.k + 1) → ZMod c.q :=
  Fin.lastCases ct.2 (Fin.addCases ct.1.1 ct.1.2)

def encodePayload (c : Config) (ct : Ciphertext c) : Payload c :=
  fun i => KEStatementEncoding.encodeNat c.bq
    (ciphertextFields c ct (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2

def payloadField (c : Config) (payload : Payload c) (i : Fin (c.m + c.k + 1)) : Nat :=
  KEStatementEncoding.decodeNat (fun j : Fin c.bq => payload (finProdFinEquiv (i,j)))

def payloadValid (c : Config) (payload : Payload c) : Bool :=
  decide (∀ i, payloadField c payload i < c.q)

def parsePayloadValues (c : Config) (payload : Payload c) : Ciphertext c :=
  (((fun i => (payloadField c payload (i.castAdd c.k).castSucc : ZMod c.q)),
    (fun i => (payloadField c payload (i.natAdd c.m).castSucc : ZMod c.q))),
    (payloadField c payload (Fin.last (c.m + c.k)) : ZMod c.q))

def parsePayload (c : Config) (payload : Payload c) : Option (Ciphertext c) :=
  if payloadValid c payload then some (parsePayloadValues c payload) else none

theorem payloadField_encode (c : Config) (ct : Ciphertext c) (i : Fin (c.m + c.k + 1)) :
    payloadField c (encodePayload c ct) i = (ciphertextFields c ct i).val % 2 ^ c.bq := by
  simp [payloadField, encodePayload, KEStatementEncoding.decodeNat_encodeNat]

theorem payloadField_encode_exact (c : Config) (hc : c.Fits) (ct : Ciphertext c)
    (i : Fin (c.m + c.k + 1)) :
    payloadField c (encodePayload c ct) i = (ciphertextFields c ct i).val := by
  rw [payloadField_encode, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (ZMod.val_lt _) hc

theorem payloadValid_encode (c : Config) (hc : c.Fits) (ct : Ciphertext c) :
    payloadValid c (encodePayload c ct) = true := by
  simp only [payloadValid, decide_eq_true_eq]
  intro i
  rw [payloadField_encode_exact c hc]
  exact ZMod.val_lt _

theorem parsePayloadValues_encode (c : Config) (hc : c.Fits) (ct : Ciphertext c) :
    parsePayloadValues c (encodePayload c ct) = ct := by
  rcases ct with ⟨⟨cA,cG⟩,c2⟩
  simp [parsePayloadValues, payloadField_encode_exact c hc, ciphertextFields]
  funext i
  change Fin.lastCases c2 (Fin.addCases cA cG) ((Fin.natAdd c.m i).castSucc) = cG i
  simp only [Fin.lastCases_castSucc, Fin.addCases_right]

theorem parsePayload_encode (c : Config) (hc : c.Fits) (ct : Ciphertext c) :
    parsePayload c (encodePayload c ct) = some ct := by
  simp [parsePayload, payloadValid_encode c hc, parsePayloadValues_encode c hc]

def encryptPayload (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c) :
    Payload c := encodePayload c (encryptTape c pk b tape)

def decryptPayload (c : Config) (sk : SecretKey c) (payload : Payload c) : Option Bool :=
  (parsePayload c payload).map (decrypt c sk)

theorem decryptPayload_encrypt (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (sk : SecretKey c) (b : Bool) (tape : EncryptionTape c) :
    decryptPayload c sk (encryptPayload c pk b tape) =
      some (decrypt c sk (encryptTape c pk b tape)) := by
  simp [decryptPayload, encryptPayload, parsePayload_encode c hc]

noncomputable def payloadLaw (c : Config) (pk : PublicKey c) (b : Bool) :
    FiniteRealLaw (Payload c) := (uniform (EncryptionTape c)).map (encryptPayload c pk b)

theorem payloadLaw_actual (c : Config) (pk : PublicKey c) (b : Bool) (test : Payload c → ℝ) :
    (payloadLaw c pk b).expect test =
      (uniform (EncryptionTape c)).expect (fun tape => test (encryptPayload c pk b tape)) := by
  simp only [payloadLaw, expect_map]

/-- The two paper-sanctioned choices are R=1 or this odd count. -/
def reliableRepetitions (N : Nat) : Nat := 16 * (N + 1) + 1

theorem reliableRepetitions_odd (N : Nat) : Odd (reliableRepetitions N) := by
  refine ⟨8 * (N + 1), ?_⟩
  unfold reliableRepetitions
  omega

abbrev RepeatedTape (c : Config) (R : Nat) := Fin R → EncryptionTape c
abbrev RepeatedPayload (c : Config) (R : Nat) := Fin (R * c.payloadLength) → Bool

def repeatEncrypt (c : Config) (R : Nat) (pk : PublicKey c) (b : Bool)
    (tapes : RepeatedTape c R) : RepeatedPayload c R :=
  fun i => encryptPayload c pk b (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

def repetitionBlock (c : Config) (R : Nat) (payload : RepeatedPayload c R)
    (i : Fin R) : Payload c := fun j => payload (finProdFinEquiv (i,j))

theorem repetitionBlock_encrypt (c : Config) (R : Nat) (pk : PublicKey c) (b : Bool)
    (tapes : RepeatedTape c R) (i : Fin R) :
    repetitionBlock c R (repeatEncrypt c R pk b tapes) i = encryptPayload c pk b (tapes i) := by
  funext j
  simp [repetitionBlock, repeatEncrypt]

def majority {R : Nat} (bits : Fin R → Bool) : Bool := decide (R / 2 < weight bits)

def repeatDecrypt (c : Config) (R : Nat) (sk : SecretKey c)
    (payload : RepeatedPayload c R) : Option Bool :=
  if ∀ i, (decryptPayload c sk (repetitionBlock c R payload i)).isSome then
    some (majority (fun i => (decryptPayload c sk (repetitionBlock c R payload i)).getD false))
  else none

theorem repeatDecrypt_encrypt (c : Config) (hc : c.Fits) (R : Nat) (pk : PublicKey c)
    (sk : SecretKey c) (b : Bool) (tapes : RepeatedTape c R) :
    repeatDecrypt c R sk (repeatEncrypt c R pk b tapes) =
      some (majority (fun i => decrypt c sk (encryptTape c pk b (tapes i)))) := by
  simp [repeatDecrypt, repetitionBlock_encrypt, decryptPayload_encrypt c hc]

noncomputable def repeatedPayloadLaw (c : Config) (R : Nat) (pk : PublicKey c) (b : Bool) :
    FiniteRealLaw (RepeatedPayload c R) :=
  (uniform (RepeatedTape c R)).map (repeatEncrypt c R pk b)

/-- Exact independence is at the complete tape level, for every fixed key. -/
theorem repeatedTape_independent (c : Config) (R : Nat) :
    uniform (RepeatedTape c R) = (uniform (EncryptionTape c)).iid R := by
  exact uniform_pi

end NuSeal.InnerMatrixScheme
