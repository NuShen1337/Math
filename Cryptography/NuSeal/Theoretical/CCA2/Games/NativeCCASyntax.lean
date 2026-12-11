import Theoretical.Transfer.CryptographicKernels

/-! Explicit classical-ROM enhancement of the native bit encryption interface.
The key pair is unchanged. These definitions do not assume CPA or CCA security.
Oracle tables are mathematical finite functions; an efficient implementation
uses lazy sampling. No fixed hash function is asserted to realize these tables.
-/
namespace NuSeal.NativeCCA

abbrev Word (n : Nat) := Fin n → Bool

structure Oracles (Seed Tape Tag : Type*) where
  coins : Seed → Tape
  confirm : Seed → Tag
  pad : Seed → Bool
  auth : Seed → Bool → Tag

structure Ciphertext (Core Tag : Type*) where
  core : Core
  confirmation : Tag
  masked : Bool
  authentication : Tag
  deriving DecidableEq

variable {Seed Tape Core Tag : Type*} [DecidableEq Core] [DecidableEq Tag]

def encrypt (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (seed : Seed) (message : Bool) : Ciphertext Core Tag :=
  let y := Bool.xor message (o.pad seed)
  ⟨enc seed (o.coins seed), o.confirm seed, y, o.auth seed y⟩

def matchesCipher (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (c : Ciphertext Core Tag) (seed : Seed) : Bool :=
  decide (enc seed (o.coins seed) = c.core ∧ o.confirm seed = c.confirmation ∧
    o.auth seed c.masked = c.authentication)

def decrypt (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (c : Ciphertext Core Tag) : Option Bool :=
  (dec c.core).bind fun seed =>
    if matchesCipher enc o c seed then some (Bool.xor c.masked (o.pad seed)) else none

/-- Restriction is on the complete ciphertext, and only after the challenge. -/
def decryptionOracle (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (challenge : Option (Ciphertext Core Tag))
    (c : Ciphertext Core Tag) : Option Bool :=
  if challenge = some c then none else decrypt enc dec o c

/-- The simulator enumerates only seeds that occurred in public oracle queries.
All four oracle domains for such a seed may be sampled together, lazily. -/
def tableDecrypt (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag)
    (seeds : List Seed) (c : Ciphertext Core Tag) : Option Bool :=
  (seeds.find? (matchesCipher enc o c)).map fun seed => Bool.xor c.masked (o.pad seed)

def GoodCoins (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) : Prop :=
  ∀ seed, dec (enc seed (o.coins seed)) = some seed

theorem honest_decrypt (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (s : Seed) (m : Bool)
    (h : dec (enc s (o.coins s)) = some s) :
    decrypt enc dec o (encrypt enc o s m) = some m := by
  simp only [decrypt, encrypt, h, Option.bind_some, matchesCipher]
  cases m <;> cases o.pad s <;> simp

omit [DecidableEq Core] [DecidableEq Tag] in
theorem good_coins_injective (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (h : GoodCoins enc dec o) :
    Function.Injective (fun s => enc s (o.coins s)) := by
  intro s t he
  have he' := congrArg dec he
  rw [h s, h t] at he'
  exact Option.some.inj he'

theorem matching_seed_decodes (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (h : GoodCoins enc dec o)
    (c : Ciphertext Core Tag) (s : Seed) (hs : matchesCipher enc o c s = true) :
    dec c.core = some s := by
  have hc : enc s (o.coins s) = c.core := (of_decide_eq_true hs).1
  rw [← hc, h s]

/-- Core mutation cannot be accepted as the same decoded seed. -/
theorem accepted_reencrypts (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (c : Ciphertext Core Tag) (m : Bool)
    (h : decrypt enc dec o c = some m) :
    ∃ s, dec c.core = some s ∧ enc s (o.coins s) = c.core ∧
      o.confirm s = c.confirmation ∧ o.auth s c.masked = c.authentication := by
  cases hd : dec c.core with
  | none => simp [decrypt, hd] at h
  | some s =>
    have hm : matchesCipher enc o c s = true := by
      by_contra hn
      simp [decrypt, hd, hn] at h
    exact ⟨s, rfl, of_decide_eq_true hm⟩

/-- A different accepted ciphertext sharing the challenge core must use the
other masked bit and its authentication value. Rejecting all such queries
would not implement the CCA2 game. -/
theorem same_core_fresh_requires_other_auth
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (s : Seed) (m out : Bool)
    (hgood : dec (enc s (o.coins s)) = some s)
    (c : Ciphertext Core Tag) (hcore : c.core = (encrypt enc o s m).core)
    (hfresh : c ≠ encrypt enc o s m) (haccept : decrypt enc dec o c = some out) :
    c.masked ≠ (encrypt enc o s m).masked ∧ o.auth s c.masked = c.authentication := by
  obtain ⟨t, ht, _, hc, ha⟩ := accepted_reencrypts enc dec o c out haccept
  have ht' : t = s := by
    have hx : dec c.core = some s := by simpa [encrypt, hcore] using hgood
    rw [hx] at ht
    exact (Option.some.inj ht).symm
  subst t
  refine ⟨?_, ha⟩
  intro hy
  apply hfresh
  cases c
  simp only [Ciphertext.mk.injEq, encrypt] at *
  exact ⟨hcore, hc.symm, hy, by simpa [hy] using ha.symm⟩

def encryptWord {n : Nat} (enc : Bool → Tape → Core)
    (s : Word n) (t : Fin n → Tape) : Fin n → Core := fun i => enc (s i) (t i)

def decodeWord {n : Nat} (dec : Core → Option Bool) (c : Fin n → Core) : Option (Word n) :=
  if ∀ i, (dec (c i)).isSome = true then some (fun i => (dec (c i)).getD false) else none

omit [DecidableEq Core] in
theorem decodeWord_correct {n : Nat} (enc : Bool → Tape → Core)
    (dec : Core → Option Bool) (s : Word n) (t : Fin n → Tape)
    (h : ∀ i, dec (enc (s i) (t i)) = some (s i)) :
    decodeWord dec (encryptWord enc s t) = some s := by
  have ha : ∀ i, (dec (encryptWord enc s t i)).isSome = true := by
    intro i
    simp [encryptWord, h i]
  rw [decodeWord, ite_eq_left ha]
  congr 1
  funext i
  simp [encryptWord, h i]

omit [DecidableEq Core] in
theorem decodeWord_failure_has_coordinate {n : Nat} (enc : Bool → Tape → Core)
    (dec : Core → Option Bool) (s : Word n) (t : Fin n → Tape)
    (h : decodeWord dec (encryptWord enc s t) ≠ some s) :
    ∃ i, dec (enc (s i) (t i)) ≠ some (s i) := by
  by_contra hn
  push Not at hn
  exact h (decodeWord_correct enc dec s t hn)

end NuSeal.NativeCCA

