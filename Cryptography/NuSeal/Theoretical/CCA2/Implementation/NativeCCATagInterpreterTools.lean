import Theoretical.CCA2.Implementation.NativeCCATagOracle

namespace NuSeal.NativeCCA.TagInterpreter
open Interaction InteractionLazy TagOracle

variable {Seed Tag Out : Type*} [DecidableEq Seed] [DecidableEq Tag]

def castTree {a b c d : Nat} (hq : a = c) (hd : b = d)
    (tree : RejectPath.Tree (TagWitness.Key Seed) Tag Out a b) :
    RejectPath.Tree (TagWitness.Key Seed) Tag Out c d := hq ▸ hd ▸ tree

theorem execute_cast {a b c d : Nat} (hq : a = c) (hd : b = d)
    (tree : RejectPath.Tree (TagWitness.Key Seed) Tag Out a b) (cache : Cache Seed Tag) (tags : Tags Seed Tag) :
    RejectPath.execute (castTree hq hd tree) cache tags = RejectPath.execute tree cache tags := by
  cases hq
  cases hd
  rfl

def padLeft {q d : Nat} (extraQ extraD : Nat)
    (tree : RejectPath.Tree (TagWitness.Key Seed) Tag Out q d) :
    RejectPath.Tree (TagWitness.Key Seed) Tag Out (extraQ+q) (extraD+d) :=
  match tree with
  | .done result => .done result
  | .query key next => castTree (by omega) rfl (.query key (fun value => padLeft extraQ extraD (next value)))
  | .probe key guess next => castTree rfl (by omega) (.probe key guess (padLeft extraQ extraD next))

theorem execute_padLeft {q d : Nat} (extraQ extraD : Nat)
    (tree : RejectPath.Tree (TagWitness.Key Seed) Tag Out q d) (cache : Cache Seed Tag) (tags : Tags Seed Tag) :
    RejectPath.execute (padLeft extraQ extraD tree) cache tags = RejectPath.execute tree cache tags := by
  induction tree generalizing cache with
  | done result => rfl
  | query key next ih =>
    simp only [padLeft,execute_cast,RejectPath.execute]
    cases hc : cache key with
    | some value => exact ih value cache
    | none => exact ih (tags key) (Function.update cache key (some (tags key)))
  | probe key guess next ih =>
    simp only [padLeft,execute_cast,RejectPath.execute]
    cases hc : cache key <;> simp only [ih]

theorem execute_query_known {q d : Nat} (key : TagWitness.Key Seed)
    (next : Tag → RejectPath.Tree (TagWitness.Key Seed) Tag Out q d)
    (cache : Cache Seed Tag) (tags : Tags Seed Tag) (ha : Agrees cache tags) :
    RejectPath.execute (.query key next) cache tags =
      RejectPath.execute (next (tags key)) (Function.update cache key (some (tags key))) tags := by
  cases hc : cache key with
  | none => simp only [RejectPath.execute,hc]
  | some value =>
    have hv := ha key value hc
    have hu : Function.update cache key (some value) = cache := by rw [← hc,Function.update_eq_self]
    rw [hv] at hu
    simp only [RejectPath.execute,hc,hv,hu]

def readSeed {q d : Nat} (seed : Seed)
    (next : Tag → Tag → Tag → RejectPath.Tree (TagWitness.Key Seed) Tag Out q d) :
    RejectPath.Tree (TagWitness.Key Seed) Tag Out (q+3) d :=
  .query (.inl seed) fun confirmation =>
    .query (.inr (seed,false)) fun low => .query (.inr (seed,true)) fun high => next confirmation low high

theorem execute_readSeed {q d : Nat} (seed : Seed)
    (next : Tag → Tag → Tag → RejectPath.Tree (TagWitness.Key Seed) Tag Out q d)
    (cache : Cache Seed Tag) (tags : Tags Seed Tag) (ha : Agrees cache tags) :
    RejectPath.execute (readSeed seed next) cache tags =
      RejectPath.execute (next (tags (.inl seed)) (tags (.inr (seed,false))) (tags (.inr (seed,true))))
        (exposeSeed cache seed (tags (.inl seed)) (tags (.inr (seed,false))) (tags (.inr (seed,true)))) tags := by
  unfold readSeed
  rw [execute_query_known _ _ cache tags ha]
  rw [execute_query_known _ _ _ tags (agrees_update cache tags ha (.inl seed))]
  rw [execute_query_known _ _ _ tags
    (agrees_update _ tags (agrees_update cache tags ha (.inl seed)) (.inr (seed,false)))]
  rfl

def readChallenge {q d : Nat} (star : Seed) (masked : Bool)
    (next : Tag → Tag → RejectPath.Tree (TagWitness.Key Seed) Tag Out q d) :
    RejectPath.Tree (TagWitness.Key Seed) Tag Out (q+2) d :=
  .query (.inl star) fun confirmation => .query (.inr (star,masked)) fun authentication =>
    next confirmation authentication

theorem execute_readChallenge {q d : Nat} (star : Seed) (masked : Bool)
    (next : Tag → Tag → RejectPath.Tree (TagWitness.Key Seed) Tag Out q d)
    (cache : Cache Seed Tag) (tags : Tags Seed Tag) (ha : Agrees cache tags) :
    RejectPath.execute (readChallenge star masked next) cache tags =
      RejectPath.execute (next (tags (.inl star)) (tags (.inr (star,masked))))
        (exposeChallenge cache star masked (tags (.inl star)) (tags (.inr (star,masked)))) tags := by
  unfold readChallenge
  rw [execute_query_known _ _ cache tags ha]
  rw [execute_query_known _ _ _ tags (agrees_update cache tags ha (.inl star))]
  rfl

end NuSeal.NativeCCA.TagInterpreter
