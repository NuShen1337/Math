import Theoretical.CCA2.Implementation.NativeCCATableLogic

set_option backward.isDefEq.respectTransparency false

/-! Total wire layout for the native public table-decryption component. -/
namespace NuSeal.NativeCCA.TableWiring
open PriorityCircuit TableLogic

def dataWidth (c t q : Nat) := 1+(1+(cipherWidth c t+(cipherWidth c t+q*rowWidth c t)))
def baseWidth (c t q : Nat) := dataWidth c t q+2
abbrev preparedWidth (c t q : Nat) := baseWidth c t q+q*t

def input {c t q : Nat} (enabled phase : Bool) (cipher challenge : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    Bits (dataWidth c t q) :=
  Fin.append (fun _ : Fin 1 => enabled) (Fin.append (fun _ : Fin 1 => phase)
    (Fin.append (encodeCipher cipher) (Fin.append (encodeCipher challenge)
      (EncodedOracleDAG.Circuit.flattenBundle (fun i => encodeRow (rows i))))))

def enabled (c t q : Nat) : Fin (baseWidth c t q) :=
  ((0 : Fin 1).castAdd (1+(cipherWidth c t+(cipherWidth c t+q*rowWidth c t)))).castAdd 2
def phase (c t q : Nat) : Fin (baseWidth c t q) :=
  (((0 : Fin 1).castAdd (cipherWidth c t+(cipherWidth c t+q*rowWidth c t))).natAdd 1).castAdd 2
def request (c t q : Nat) (i : Fin (cipherWidth c t)) : Fin (baseWidth c t q) :=
  (((i.castAdd (cipherWidth c t+q*rowWidth c t)).natAdd 1).natAdd 1).castAdd 2
def challenge (c t q : Nat) (i : Fin (cipherWidth c t)) : Fin (baseWidth c t q) :=
  ((((i.castAdd (q*rowWidth c t)).natAdd (cipherWidth c t)).natAdd 1).natAdd 1).castAdd 2
def row (c t q : Nat) (i : Fin q) (j : Fin (rowWidth c t)) : Fin (baseWidth c t q) :=
  ((((finProdFinEquiv (i,j)).natAdd (cipherWidth c t)).natAdd (cipherWidth c t)).natAdd 1).natAdd 1 |>.castAdd 2

def occupiedIndex (c t : Nat) : Fin (rowWidth c t) :=
  (0 : Fin 1).castAdd (c+(t+(1+(t+t))))
def coreIndex (c t : Nat) (i : Fin c) : Fin (rowWidth c t) := (i.castAdd (t+(1+(t+t)))).natAdd 1
def confirmationIndex (c t : Nat) (i : Fin t) : Fin (rowWidth c t) := ((i.castAdd (1+(t+t))).natAdd c).natAdd 1
def padIndex (c t : Nat) : Fin (rowWidth c t) := ((((0 : Fin 1).castAdd (t+t)).natAdd t).natAdd c).natAdd 1
def authFalseIndex (c t : Nat) (i : Fin t) : Fin (rowWidth c t) := (((i.castAdd t).natAdd 1).natAdd t).natAdd c |>.natAdd 1
def authTrueIndex (c t : Nat) (i : Fin t) : Fin (rowWidth c t) := (((i.natAdd t).natAdd 1).natAdd t).natAdd c |>.natAdd 1

def one (c t q : Nat) : Fin (baseWidth c t q) := (0 : Fin 2).natAdd (dataWidth c t q)
def zero (c t q : Nat) : Fin (baseWidth c t q) := (1 : Fin 2).natAdd (dataWidth c t q)

theorem input_enabled {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    CacheCircuit.pinned (input e p cipher ch rows) (enabled c t q) = e := by simp [enabled,input,CacheCircuit.pinned]
theorem input_phase {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    CacheCircuit.pinned (input e p cipher ch rows) (phase c t q) = p := by simp [phase,input,CacheCircuit.pinned]
theorem input_request {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    CacheCircuit.pinned (input e p cipher ch rows) ∘ request c t q = encodeCipher cipher := by
  funext i
  simp [request,input,CacheCircuit.pinned]
theorem input_challenge {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) :
    CacheCircuit.pinned (input e p cipher ch rows) ∘ challenge c t q = encodeCipher ch := by
  funext i
  simp [challenge,input,CacheCircuit.pinned]
theorem input_row {c t q : Nat} (e p : Bool) (cipher ch : Cipher c t) (rows : Fin q → TableLogic.Row c t) (i : Fin q) :
    CacheCircuit.pinned (input e p cipher ch rows) ∘ row c t q i = encodeRow (rows i) := by
  funext j
  simp [row,input,CacheCircuit.pinned]

@[simp] theorem row_occupied {c t : Nat} (r : TableLogic.Row c t) : encodeRow r (occupiedIndex c t) = r.occupied := by
  simp [encodeRow,occupiedIndex]
@[simp] theorem row_core {c t : Nat} (r : TableLogic.Row c t) (i : Fin c) : encodeRow r (coreIndex c t i) = r.core i := by
  simp [encodeRow,coreIndex]
@[simp] theorem row_confirmation {c t : Nat} (r : TableLogic.Row c t) (i : Fin t) : encodeRow r (confirmationIndex c t i) = r.confirmation i := by
  simp [encodeRow,confirmationIndex]
@[simp] theorem row_pad {c t : Nat} (r : TableLogic.Row c t) : encodeRow r (padIndex c t) = r.pad := by
  simp [encodeRow,padIndex]
@[simp] theorem row_authFalse {c t : Nat} (r : TableLogic.Row c t) (i : Fin t) : encodeRow r (authFalseIndex c t i) = r.authentication false i := by
  simp [encodeRow,authFalseIndex]
@[simp] theorem row_authTrue {c t : Nat} (r : TableLogic.Row c t) (i : Fin t) : encodeRow r (authTrueIndex c t i) = r.authentication true i := by
  simp [encodeRow,authTrueIndex]
  have hi : i.addNat t = i.natAdd t := by
    apply Fin.ext
    simp only [Fin.addNat,Fin.natAdd]
    omega
  rw [hi,Fin.append_right]

@[simp] theorem cipher_core {c t : Nat} (cipher : Cipher c t) (i : Fin c) : encodeCipher cipher (coreWire c t i) = cipher.core i := by
  simp [encodeCipher,coreWire]
@[simp] theorem cipher_confirmation {c t : Nat} (cipher : Cipher c t) (i : Fin t) : encodeCipher cipher (confirmationWire c t i) = cipher.confirmation i := by
  simp [encodeCipher,confirmationWire]
@[simp] theorem cipher_masked {c t : Nat} (cipher : Cipher c t) : encodeCipher cipher (maskedWire c t) = cipher.masked := by
  simp [encodeCipher,maskedWire]
@[simp] theorem cipher_authentication {c t : Nat} (cipher : Cipher c t) (i : Fin t) : encodeCipher cipher (authenticationWire c t i) = cipher.authentication i := by
  simp [encodeCipher,authenticationWire]

def decodeRow {c t : Nat} (x : Bits (rowWidth c t)) : TableLogic.Row c t :=
  ⟨x (occupiedIndex c t),x ∘ coreIndex c t,x ∘ confirmationIndex c t,x (padIndex c t),
    fun bit => if bit then x ∘ authTrueIndex c t else x ∘ authFalseIndex c t⟩

theorem encode_decode_row {c t : Nat} (x : Bits (rowWidth c t)) : encodeRow (decodeRow x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [encodeRow,decodeRow,occupiedIndex,Fin.eq_zero j]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [encodeRow,decodeRow,coreIndex]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [encodeRow,decodeRow,confirmationIndex]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [encodeRow,decodeRow,padIndex,Fin.eq_zero j]
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp [encodeRow,decodeRow,authFalseIndex]
          · simp only [encodeRow,decodeRow,Fin.append_right,Function.comp_apply,↓reduceIte,authTrueIndex]

structure Input (c t q : Nat) where
  enabled : Bool
  phase : Bool
  cipher : Cipher c t
  challenge : Cipher c t
  rows : Fin q → TableLogic.Row c t

def decodeInput {c t q : Nat} (x : Bits (dataWidth c t q)) : Input c t q :=
  let y := CacheCircuit.pinned x
  ⟨y (enabled c t q),y (phase c t q),decodeCipher (y ∘ request c t q),
    decodeCipher (y ∘ challenge c t q),fun r => decodeRow (y ∘ row c t q r)⟩

theorem input_roundtrip {c t q : Nat} (x : Bits (dataWidth c t q)) :
    input (decodeInput x).enabled (decodeInput x).phase (decodeInput x).cipher
      (decodeInput x).challenge (decodeInput x).rows = x := by
  simp only [decodeInput,input,encode_decode]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [CacheCircuit.pinned,enabled,Fin.eq_zero j]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [CacheCircuit.pinned,phase,Fin.eq_zero j]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [CacheCircuit.pinned,request,Function.comp_def]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [CacheCircuit.pinned,challenge,Function.comp_def]
        · obtain ⟨⟨r,b⟩,rfl⟩ := finProdFinEquiv.surjective j
          simp [EncodedOracleDAG.Circuit.flattenBundle_apply,encode_decode_row,row,CacheCircuit.pinned,Function.comp_def]

end NuSeal.NativeCCA.TableWiring
