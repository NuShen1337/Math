import Theoretical.CCA2.Implementation.NativeCCALocalTable
import Theoretical.CCA2.Games.NativeCCARejectPath

/-! A concrete hidden-tag witness for a real accepted unlisted-seed query.
The selection uses the secret decoder only as a ghost proof instrument. It
is not supplied to the public reduction. Each decryption query selects at
most one tag, before looking at that hidden tag's value.
-/
namespace NuSeal.NativeCCA.TagWitness

abbrev Key (Seed : Type*) := Sum Seed (Seed × Bool)

def value {Seed Tape Tag : Type*} (o : Oracles Seed Tape Tag) : Key Seed → Tag
  | .inl seed => o.confirm seed
  | .inr (seed,masked) => o.auth seed masked

variable {Seed Tape Core Tag : Type*} [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

def Exposed (seeds : List Seed) (star : Seed) (challenge : Option (Ciphertext Core Tag)) :
    Key Seed → Prop
  | .inl seed => seed ∈ seeds ∨ (seed = star ∧ challenge.isSome)
  | .inr (seed,masked) => seed ∈ seeds ∨
      (seed = star ∧ ∃ ch, challenge = some ch ∧ masked = ch.masked)

def select (dec : Core → Option Seed) (seeds : List Seed) (star : Seed)
    (challenge : Option (Ciphertext Core Tag)) (c : Ciphertext Core Tag) :
    Option (Key Seed × Tag) :=
  (dec c.core).bind fun seed =>
    if seed ∈ seeds then none else
    match challenge with
    | none => some (.inl seed,c.confirmation)
    | some ch =>
      if seed = star then
        if c.masked = ch.masked then none else some (.inr (seed,c.masked),c.authentication)
      else some (.inl seed,c.confirmation)

omit [DecidableEq Core] [DecidableEq Tag] in
theorem selected_unexposed (dec : Core → Option Seed) (seeds : List Seed) (star : Seed)
    (challenge : Option (Ciphertext Core Tag)) (c : Ciphertext Core Tag)
    (key : Key Seed) (guess : Tag) (h : select dec seeds star challenge c = some (key,guess)) :
    ¬ Exposed seeds star challenge key := by
  cases hd : dec c.core with
  | none => simp [select,hd] at h
  | some seed =>
    by_cases hs : seed ∈ seeds
    · simp [select,hd,hs] at h
    · cases challenge with
      | none =>
        simp only [select,hd,Option.bind_some,hs,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp [Exposed,hs]
      | some ch =>
        by_cases ht : seed = star
        · subst seed
          by_cases hm : c.masked = ch.masked
          · simp [select,hd,hs,hm] at h
          · simp only [select,hd,Option.bind_some,hs,hm,↓reduceIte,
              Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            simp [Exposed,hs,hm]
        · simp only [select,hd,Option.bind_some,hs,ht,↓reduceIte,
            Option.some.injEq,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          simp [Exposed,hs,ht]

omit [DecidableEq Seed] in
theorem accepted_same_seed_mask (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (star : Seed) (message out : Bool)
    (c : Ciphertext Core Tag) (hd : dec c.core = some star)
    (ha : decrypt enc dec o c = some out)
    (hm : c.masked = (encrypt enc o star message).masked) :
    c = encrypt enc o star message := by
  obtain ⟨seed,hs,hcore,hconfirm,hauth⟩ := accepted_reencrypts enc dec o c out ha
  have hseed : seed = star := Option.some.inj (hs.symm.trans hd)
  subst seed
  cases c
  simp only [encrypt] at hm ⊢
  simp_all

/-- An accepted decryption with an unlisted decoded seed produces a selected
unexposed tag equality. This includes pre-challenge queries and allowed
same-core modifications; only the complete challenge is excluded. -/
theorem accepted_unlisted_witness (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (o : Oracles Seed Tape Tag) (seeds : List Seed) (star : Seed) (message out : Bool)
    (challenge : Option (Ciphertext Core Tag))
    (hc : ∀ ch, challenge = some ch → ch = encrypt enc o star message)
    (c : Ciphertext Core Tag)
    (ha : decryptionOracle enc dec o challenge c = some out)
    (hunlisted : ∀ seed, dec c.core = some seed → seed ∉ seeds) :
    ∃ key guess, select dec seeds star challenge c = some (key,guess) ∧
      ¬ Exposed seeds star challenge key ∧ value o key = guess := by
  have hne : challenge ≠ some c := by
    intro he
    simp [decryptionOracle,he] at ha
  have hd : decrypt enc dec o c = some out := by
    simpa only [decryptionOracle,hne,↓reduceIte] using ha
  obtain ⟨seed,hseed,hcore,hconfirm,hauth⟩ := accepted_reencrypts enc dec o c out hd
  have hs := hunlisted seed hseed
  have finish : ∀ key guess, select dec seeds star challenge c = some (key,guess) →
      value o key = guess → ∃ key guess, select dec seeds star challenge c = some (key,guess) ∧
        ¬ Exposed seeds star challenge key ∧ value o key = guess := by
    intro key guess hsel hv
    exact ⟨key,guess,hsel,selected_unexposed dec seeds star challenge c key guess hsel,hv⟩
  cases hch : challenge with
  | none =>
    rw [hch] at finish
    apply finish (.inl seed) c.confirmation
    · simp [select,hseed,hs]
    · exact hconfirm
  | some ch =>
    rw [hch] at finish
    by_cases ht : seed = star
    · subst seed
      have hm : c.masked ≠ ch.masked := by
        intro he
        have heq := accepted_same_seed_mask enc dec o star message out c hseed hd
          (by simpa only [hc ch hch] using he)
        have hcc : c = ch := heq.trans (hc ch hch).symm
        exact hne (hch.trans (congrArg some hcc.symm))
      apply finish (.inr (star,c.masked)) c.authentication
      · simp [select,hseed,hs,hm]
      · exact hauth
    · apply finish (.inl seed) c.confirmation
      · simp [select,hseed,hs,ht]
      · exact hconfirm

end NuSeal.NativeCCA.TagWitness
