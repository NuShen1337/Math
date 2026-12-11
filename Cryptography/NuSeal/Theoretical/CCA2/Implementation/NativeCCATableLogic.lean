import Theoretical.CCA2.Games.NativeCCAInteraction
import Theoretical.CCA2.Implementation.NativeCCACacheCircuit

set_option backward.isDefEq.respectTransparency false

/-! The public table-decryption interface, with a total fixed-width codec.
Cached cores are supplied by public re-encryption in the enclosing simulator.
No secret decoder occurs in this interface. It covers arbitrary cache rows,
including collisions and conflicting entries, with newest-first lookup.
-/
namespace NuSeal.NativeCCA.TableLogic
open PriorityCircuit

structure Row (c t : Nat) where
  occupied : Bool
  core : Bits c
  confirmation : Bits t
  pad : Bool
  authentication : Bool → Bits t

abbrev Cipher (c t : Nat) := Ciphertext (Bits c) (Bits t)

def rowMatches {c t : Nat} (row : Row c t) (cipher : Cipher c t) : Bool :=
  row.occupied && decide (row.core = cipher.core ∧ row.confirmation = cipher.confirmation ∧
    row.authentication cipher.masked = cipher.authentication)

def lookup {c t : Nat} (cipher : Cipher c t) : List (Row c t) → Option Bool
  | [] => none
  | row::rest => if rowMatches row cipher then some (Bool.xor cipher.masked row.pad) else lookup cipher rest

def decrypt {c t : Nat} (enabled phase : Bool) (challenge cipher : Cipher c t)
    (history : List (Row c t)) : Option Bool :=
  if enabled && !(phase && decide (cipher = challenge)) then lookup cipher history else none

def sourceRow {Seed Tape : Type*} {c t : Nat} (enc : Seed → Tape → Bits c)
    (o : Oracles Seed Tape (Bits t)) (seed : Seed) : Row c t :=
  ⟨true,enc seed (o.coins seed),o.confirm seed,o.pad seed,o.auth seed⟩

theorem matches_source {Seed Tape : Type*} {c t : Nat} (enc : Seed → Tape → Bits c)
    (o : Oracles Seed Tape (Bits t)) (seed : Seed) (cipher : Cipher c t) :
    rowMatches (sourceRow enc o seed) cipher = matchesCipher enc o cipher seed := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowMatches,sourceRow,matchesCipher,Bool.and_eq_true,decide_eq_true_eq,
    true_and]

theorem lookup_source {Seed Tape : Type*} {c t : Nat} (enc : Seed → Tape → Bits c)
    (o : Oracles Seed Tape (Bits t)) (seeds : List Seed) (cipher : Cipher c t) :
    lookup cipher (seeds.map (sourceRow enc o)) = tableDecrypt enc o seeds cipher := by
  induction seeds with
  | nil => rfl
  | cons seed seeds ih =>
    simp only [List.map_cons,lookup,matches_source,tableDecrypt,List.find?_cons]
    cases matchesCipher enc o cipher seed <;> simp [ih,tableDecrypt,sourceRow]

/-- Challenge equality uses every canonical ciphertext field, and is active
only in the post-challenge phase. Enabled pre-challenge queries remain valid. -/
theorem decrypt_source {Seed Tape : Type*} {c t : Nat} (enc : Seed → Tape → Bits c)
    (o : Oracles Seed Tape (Bits t)) (seeds : List Seed) (phase : Bool)
    (challenge cipher : Cipher c t) :
    decrypt true phase challenge cipher (seeds.map (sourceRow enc o)) =
      Interaction.tableOracle enc o (if phase then some challenge else none) seeds cipher := by
  cases phase with
  | false => simp [decrypt,Interaction.tableOracle,lookup_source]
  | true =>
    by_cases h : cipher = challenge
    · subst cipher
      simp [decrypt,Interaction.tableOracle]
    · have hs : challenge ≠ cipher := Ne.symm h
      simp [decrypt,Interaction.tableOracle,h,hs,lookup_source]

theorem decrypt_disabled {c t : Nat} (phase : Bool) (challenge cipher : Cipher c t) (history : List (Row c t)) :
    decrypt false phase challenge cipher history = none := by simp [decrypt]

def cipherWidth (c t : Nat) := c+(t+(1+t))
def rowWidth (c t : Nat) := 1+(c+(t+(1+(t+t))))

def encodeCipher {c t : Nat} (cipher : Cipher c t) : Bits (cipherWidth c t) :=
  Fin.append cipher.core (Fin.append cipher.confirmation
    (Fin.append (fun _ : Fin 1 => cipher.masked) cipher.authentication))

def coreWire (c t : Nat) (i : Fin c) : Fin (cipherWidth c t) := i.castAdd (t+(1+t))
def confirmationWire (c t : Nat) (i : Fin t) : Fin (cipherWidth c t) := (i.castAdd (1+t)).natAdd c
def maskedWire (c t : Nat) : Fin (cipherWidth c t) := (((0 : Fin 1).castAdd t).natAdd t).natAdd c
def authenticationWire (c t : Nat) (i : Fin t) : Fin (cipherWidth c t) := ((i.natAdd 1).natAdd t).natAdd c

def decodeCipher {c t : Nat} (x : Bits (cipherWidth c t)) : Cipher c t :=
  ⟨x ∘ coreWire c t,x ∘ confirmationWire c t,x (maskedWire c t),x ∘ authenticationWire c t⟩

theorem decode_encode {c t : Nat} (cipher : Cipher c t) : decodeCipher (encodeCipher cipher) = cipher := by
  have hc : encodeCipher cipher ∘ coreWire c t = cipher.core := by
    funext i
    change encodeCipher cipher (coreWire c t i) = _
    simp [encodeCipher,coreWire]
  have hj : encodeCipher cipher ∘ confirmationWire c t = cipher.confirmation := by
    funext i
    change encodeCipher cipher (confirmationWire c t i) = _
    simp [encodeCipher,confirmationWire]
  have ht : encodeCipher cipher ∘ authenticationWire c t = cipher.authentication := by
    funext i
    change encodeCipher cipher (authenticationWire c t i) = _
    simp [encodeCipher,authenticationWire]
  have hm : encodeCipher cipher (maskedWire c t) = cipher.masked := by
    simp [encodeCipher,maskedWire]
  simp only [decodeCipher,hc,hj,ht,hm]

theorem encode_decode {c t : Nat} (x : Bits (cipherWidth c t)) : encodeCipher (decodeCipher x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [encodeCipher,decodeCipher,coreWire]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [encodeCipher,decodeCipher,confirmationWire]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [encodeCipher,decodeCipher,maskedWire,Fin.eq_zero j]
      · simp [encodeCipher,decodeCipher,authenticationWire]

theorem encode_injective {c t : Nat} : Function.Injective (@encodeCipher c t) :=
  Function.LeftInverse.injective decode_encode

def encodeRow {c t : Nat} (row : Row c t) : Bits (rowWidth c t) :=
  Fin.append (fun _ : Fin 1 => row.occupied) (Fin.append row.core (Fin.append row.confirmation
    (Fin.append (fun _ : Fin 1 => row.pad) (Fin.append (row.authentication false) (row.authentication true)))))

def encodeReply : Option Bool → Bits 2
  | none => ![false,false]
  | some bit => ![true,bit]

def decodeReply (reply : Bits 2) : Option Bool := if reply 0 then some (reply 1) else none

theorem decode_encode_reply (reply : Option Bool) : decodeReply (encodeReply reply) = reply := by
  cases reply <;> simp [decodeReply,encodeReply]

def matchWidth (c t : Nat) := c+(t+t)
def cipherKey {c t : Nat} (cipher : Cipher c t) : Bits (matchWidth c t) :=
  Fin.append cipher.core (Fin.append cipher.confirmation cipher.authentication)
def rowKey {c t : Nat} (row : Row c t) (masked : Bool) : Bits (matchWidth c t) :=
  Fin.append row.core (Fin.append row.confirmation (row.authentication masked))

theorem key_eq_iff {c t : Nat} (cipher : Cipher c t) (row : Row c t) :
    cipherKey cipher = rowKey row cipher.masked ↔
      row.core = cipher.core ∧ row.confirmation = cipher.confirmation ∧
        row.authentication cipher.masked = cipher.authentication := by
  constructor
  · intro h
    have hc := congrArg (fun x : Bits (matchWidth c t) => fun i : Fin c => x (i.castAdd (t+t))) h
    have hj := congrArg (fun x : Bits (matchWidth c t) => fun i : Fin t => x ((i.castAdd t).natAdd c)) h
    have ht := congrArg (fun x : Bits (matchWidth c t) => fun i : Fin t => x ((i.natAdd t).natAdd c)) h
    simp only [cipherKey,rowKey,Fin.append_left,Fin.append_right] at hc hj ht
    exact ⟨hc.symm,hj.symm,ht.symm⟩
  · rintro ⟨hc,hj,ht⟩
    simp only [cipherKey,rowKey,hc,hj,ht]

def candidate {c t : Nat} (cipher : Cipher c t) (row : Row c t) : PriorityCircuit.Row (matchWidth c t) 1 :=
  (row.occupied,rowKey row cipher.masked,fun _ => row.pad)

theorem candidate_match {c t : Nat} (cipher : Cipher c t) (row : Row c t) :
    (row.occupied && decide (cipherKey cipher = rowKey row cipher.masked)) = rowMatches row cipher := by
  unfold rowMatches
  apply congrArg (fun bit => row.occupied && bit)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using key_eq_iff cipher row

def lookupPad {c t : Nat} (cipher : Cipher c t) : List (Row c t) → Option Bool
  | [] => none
  | row::rest => if rowMatches row cipher then some row.pad else lookupPad cipher rest

theorem lookup_eq_pad {c t : Nat} (cipher : Cipher c t) (rows : List (Row c t)) :
    lookup cipher rows = (lookupPad cipher rows).map (Bool.xor cipher.masked) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [lookup,lookupPad]
    cases rowMatches row cipher <;> simp [ih]

theorem pack_bool (found value : Bool) : pack found (fun _ : Fin 1 => value) = ![found,value] := by
  funext i
  fin_cases i
  · change Fin.append (fun _ : Fin 1 => found) (fun _ : Fin 1 => value) ((0 : Fin 1).castAdd 1) = found
    rw [Fin.append_left]
  · change Fin.append (fun _ : Fin 1 => found) (fun _ : Fin 1 => value) ((0 : Fin 1).natAdd 1) = value
    rw [Fin.append_right]

theorem selected_pad {c t : Nat} (cipher : Cipher c t) (rows : List (Row c t)) :
    listLookup (cipherKey cipher) (fun _ : Fin 1 => false) (rows.map (candidate cipher)) =
      encodeReply (lookupPad cipher rows) := by
  induction rows with
  | nil => simp [listLookup,encodeReply,pack_bool,lookupPad]
  | cons row rows ih =>
    simp only [List.map_cons,listLookup,candidate,candidate_match,lookupPad]
    cases rowMatches row cipher
    · simpa only [Bool.false_eq_true,↓reduceIte] using ih
    · simp only [↓reduceIte]
      simp only [pack_bool,encodeReply]

def finish {c t : Nat} (enabled phase : Bool) (challenge cipher : Cipher c t) (selection : Bits 2) : Bits 2 :=
  let accepted := (enabled && !(phase && decide (cipher = challenge))) && selection 0
  ![accepted,accepted && Bool.xor cipher.masked (selection 1)]

theorem finish_selected {c t : Nat} (enabled phase : Bool) (challenge cipher : Cipher c t) (rows : List (Row c t)) :
    finish enabled phase challenge cipher
      (listLookup (cipherKey cipher) (fun _ : Fin 1 => false) (rows.map (candidate cipher))) =
      encodeReply (decrypt enabled phase challenge cipher rows) := by
  rw [selected_pad]
  cases hp : lookupPad cipher rows <;>
    cases hg : enabled && !(phase && decide (cipher = challenge)) <;>
      simp only [finish,decrypt,lookup_eq_pad,hp,hg,encodeReply]
  all_goals simp

end NuSeal.NativeCCA.TableLogic

