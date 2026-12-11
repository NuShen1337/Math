import Theoretical.CCA2.Games.NativeCCAChallengeCoupling

/-! Split G/H from the independent J/T table and track exactly which tag
addresses are available to the trusted simulator cache. A public seed query
may fill all three of its tags internally; the adversary still receives only
the requested projection. The analysis may fix all G/H values first; the tag
interpreter still receives uncached tags only by queries.
-/
namespace NuSeal.NativeCCA.TagOracle
open FiniteRealLaw Interaction InteractionLazy

abbrev Base (Seed Tape : Type*) := Seed → Tape × Bool
abbrev Tags (Seed Tag : Type*) := TagWitness.Key Seed → Tag
abbrev Cache (Seed Tag : Type*) := LazyOracle.Cache (TagWitness.Key Seed) Tag

def join {Seed Tape Tag : Type*} (base : Base Seed Tape) (tags : Tags Seed Tag) : Seed → Bundle Tape Tag :=
  fun seed => ((base seed).1,tags (.inl seed),(base seed).2,fun masked => tags (.inr (seed,masked)))

def split {Seed Tape Tag : Type*} (full : Seed → Bundle Tape Tag) : Base Seed Tape × Tags Seed Tag :=
  (fun seed => ((full seed).1,(full seed).2.2.1),TagWitness.value (oracles full))

theorem split_join {Seed Tape Tag : Type*} (base : Base Seed Tape) (tags : Tags Seed Tag) :
    split (join base tags) = (base,tags) := by
  apply Prod.ext
  · rfl
  · funext key
    cases key <;> rfl

theorem join_split {Seed Tape Tag : Type*} (full : Seed → Bundle Tape Tag) :
    join (split full).1 (split full).2 = full := by
  funext seed
  rfl

def splitEquiv (Seed Tape Tag : Type*) : (Seed → Bundle Tape Tag) ≃ Base Seed Tape × Tags Seed Tag where
  toFun := split
  invFun pair := join pair.1 pair.2
  left_inv := join_split
  right_inv pair := split_join pair.1 pair.2

theorem uniform_split {Seed Tape Tag : Type*} [Fintype Seed] [DecidableEq Seed] [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag] :
    (uniform (Seed → Bundle Tape Tag)).map split =
      (uniform (Base Seed Tape)).joint (fun _ => uniform (Tags Seed Tag)) := by
  calc
    _ = uniform (Base Seed Tape × Tags Seed Tag) := uniform_map_equivalence (splitEquiv Seed Tape Tag)
    _ = _ := uniform_prod

theorem uniform_join_expect {Seed Tape Tag : Type*} [Fintype Seed] [DecidableEq Seed] [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag] (test : (Seed → Bundle Tape Tag) → ℝ) :
    (uniform (Seed → Bundle Tape Tag)).expect test =
      (uniform (Base Seed Tape)).expect (fun base => (uniform (Tags Seed Tag)).expect
        (fun tags => test (join base tags))) := by
  have h := congrArg (fun law : FiniteRealLaw (Base Seed Tape × Tags Seed Tag) =>
    law.expect (fun pair => test (join pair.1 pair.2))) (uniform_split (Seed := Seed) (Tape := Tape) (Tag := Tag))
  simpa only [expect_map,expect_joint,join_split] using h

def Domain {Seed Core Tag : Type*} (cache : Cache Seed Tag) (seeds : List Seed)
    (star : Seed) (challenge : Option (Ciphertext Core Tag)) : Prop :=
  ∀ key, cache key ≠ none ↔ TagWitness.Exposed seeds star challenge key

variable {Seed Tape Core Tag : Type*} [DecidableEq Seed]

def exposeSeed (cache : Cache Seed Tag) (seed : Seed) (confirmation low high : Tag) : Cache Seed Tag :=
  Function.update (Function.update (Function.update cache (.inl seed) (some confirmation))
    (.inr (seed,false)) (some low)) (.inr (seed,true)) (some high)

def exposeChallenge (cache : Cache Seed Tag) (star : Seed) (masked : Bool)
    (confirmation authentication : Tag) : Cache Seed Tag :=
  Function.update (Function.update cache (.inl star) (some confirmation))
    (.inr (star,masked)) (some authentication)

omit [DecidableEq Seed] in
theorem empty_domain (star : Seed) :
    Domain (LazyOracle.empty : Cache Seed Tag) [] star (none : Option (Ciphertext Core Tag)) := by
  intro key
  cases key with
  | inl seed => simp [LazyOracle.empty,TagWitness.Exposed]
  | inr pair => simp [LazyOracle.empty,TagWitness.Exposed]

theorem domain_expose_seed (cache : Cache Seed Tag) (seeds : List Seed) (star : Seed)
    (challenge : Option (Ciphertext Core Tag)) (hd : Domain cache seeds star challenge)
    (seed : Seed) (confirmation low high : Tag) :
    Domain (exposeSeed cache seed confirmation low high) (seed::seeds) star challenge := by
  intro key
  cases key with
  | inl s =>
    by_cases hs : s = seed
    · subst s
      simp [exposeSeed,TagWitness.Exposed]
    · simpa [exposeSeed,Function.update,TagWitness.Exposed,hs] using hd (.inl s)
  | inr pair =>
    rcases pair with ⟨s,b⟩
    by_cases hs : s = seed
    · subst s
      cases b <;> simp [exposeSeed,TagWitness.Exposed]
    · cases b with
      | false => simpa [exposeSeed,Function.update,TagWitness.Exposed,hs] using hd (.inr (s,false))
      | true => simpa [exposeSeed,Function.update,TagWitness.Exposed,hs] using hd (.inr (s,true))

theorem domain_expose_challenge (cache : Cache Seed Tag) (seeds : List Seed) (star : Seed)
    (hd : Domain cache seeds star (none : Option (Ciphertext Core Tag))) (challenge : Ciphertext Core Tag) :
    Domain (exposeChallenge cache star challenge.masked challenge.confirmation challenge.authentication)
      seeds star (some challenge) := by
  intro key
  cases key with
  | inl seed =>
    by_cases hs : seed = star
    · subst seed
      simp [exposeChallenge,TagWitness.Exposed]
    · simpa [exposeChallenge,Function.update,TagWitness.Exposed,hs] using hd (.inl seed)
  | inr pair =>
    rcases pair with ⟨seed,b⟩
    by_cases hs : seed = star
    · subst seed
      by_cases hb : b = challenge.masked
      · subst b
        simp [exposeChallenge,TagWitness.Exposed]
      · simpa [exposeChallenge,Function.update,TagWitness.Exposed,hb] using hd (.inr (star,b))
    · simpa [exposeChallenge,Function.update,TagWitness.Exposed,hs] using hd (.inr (seed,b))

theorem agrees_expose_seed (cache : Cache Seed Tag) (tags : Tags Seed Tag)
    (ha : Agrees cache tags) (seed : Seed) :
    Agrees (exposeSeed cache seed (tags (.inl seed)) (tags (.inr (seed,false))) (tags (.inr (seed,true)))) tags := by
  exact agrees_update _ tags (agrees_update _ tags (agrees_update cache tags ha (.inl seed))
    (.inr (seed,false))) (.inr (seed,true))

theorem agrees_expose_challenge (cache : Cache Seed Tag) (tags : Tags Seed Tag)
    (ha : Agrees cache tags) (star : Seed) (masked : Bool) :
    Agrees (exposeChallenge cache star masked (tags (.inl star)) (tags (.inr (star,masked)))) tags := by
  exact agrees_update _ tags (agrees_update cache tags ha (.inl star)) (.inr (star,masked))

omit [DecidableEq Seed] in
theorem cached_value (cache : Cache Seed Tag) (tags : Tags Seed Tag) (fallback : Tag)
    (seeds : List Seed) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    (ha : Agrees cache tags) (hd : Domain cache seeds star challenge)
    (key : TagWitness.Key Seed) (hex : TagWitness.Exposed seeds star challenge key) :
    (cache key).getD fallback = tags key := by
  cases hc : cache key with
  | none => exact ((hd key).mpr hex hc).elim
  | some value => exact ha key value hc

omit [DecidableEq Seed] in
theorem listed_row (cache : Cache Seed Tag) (tags : Tags Seed Tag) (fallback : Tag)
    (base : Base Seed Tape) (seeds : List Seed) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    (ha : Agrees cache tags) (hd : Domain cache seeds star challenge) (seed : Seed) (hs : seed ∈ seeds) :
    join base (fun key => (cache key).getD fallback) seed = join base tags seed := by
  unfold join
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact cached_value cache tags fallback seeds star challenge ha hd (.inl seed) (Or.inl hs)
    · apply Prod.ext
      · rfl
      · funext b
        exact cached_value cache tags fallback seeds star challenge ha hd (.inr (seed,b)) (Or.inl hs)

omit [DecidableEq Seed] in
theorem cached_tableOracle [DecidableEq Core] [DecidableEq Tag]
    (enc : Seed → Tape → Core) (cache : Cache Seed Tag) (tags : Tags Seed Tag) (fallback : Tag)
    (base : Base Seed Tape) (seeds : List Seed) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    (ha : Agrees cache tags) (hd : Domain cache seeds star challenge) (c : Ciphertext Core Tag) :
    tableOracle enc (oracles (join base (fun key => (cache key).getD fallback))) challenge seeds c =
      tableOracle enc (oracles (join base tags)) challenge seeds c :=
  Reprogram.tableOracle_congr enc _ _ seeds
    (listed_row cache tags fallback base seeds star challenge ha hd) challenge c

end NuSeal.NativeCCA.TagOracle
