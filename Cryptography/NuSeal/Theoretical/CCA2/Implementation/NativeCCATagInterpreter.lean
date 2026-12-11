import Theoretical.CCA2.Implementation.NativeCCATagInterpreterTools

/-! Compile the actual table-game tag monitor into the all-reject model.
G/H and the honest key are fixed independent context. Full hidden J/T tables
are not compiler inputs. A decryption query emits at most one ghost probe;
its value never determines the public continuation.
-/
namespace NuSeal.NativeCCA.TagInterpreter
open Interaction InteractionLazy TagOracle

variable {Seed Tape Core Tag Result Out : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

def compileThen (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (base : Base Seed Tape) (fallback : Tag) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    {rQ rD : Nat} (finish : Result → List Seed → Cache Seed Tag →
      RejectPath.Tree (TagWitness.Key Seed) Tag Out rQ rD)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : Cache Seed Tag) :
    RejectPath.Tree (TagWitness.Key Seed) Tag Out (3*q+rQ) (d+rD) :=
  match program with
  | .done result => padLeft (3*q) d (finish result seeds cache)
  | .publicQuery req next => castTree (by omega) rfl (readSeed req.seed fun confirmation low high =>
      let nextCache := exposeSeed cache req.seed confirmation low high
      let reply := answer (oracles (join base (fun key => (nextCache key).getD fallback))) req
      compileThen enc dec base fallback star challenge finish (next reply) (req.seed::seeds) nextCache)
  | .decryptQuery c next =>
    let reply := tableOracle enc (oracles (join base (fun key => (cache key).getD fallback))) challenge seeds c
    let later := compileThen enc dec base fallback star challenge finish (next reply) seeds cache
    match TagWitness.select dec seeds star challenge c with
    | none => castTree (by omega) (by omega) (padLeft 0 1 later)
    | some (key,guess) => castTree rfl (by omega) (.probe key guess later)

omit [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag] in
theorem tag_values (base : Base Seed Tape) (tags : Tags Seed Tag) :
    TagWitness.value (oracles (join base tags)) = tags := by
  funext key
  cases key <;> rfl

/-- Exact equality of the private bad flag, not just an upper bound. Its
continuation uses the same public replies, state, challenge and seed list as
the concrete table interpreter. The exposure-domain invariant prevents a
selected hidden address from already being present in the tag cache. -/
theorem compileThen_flag (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (base : Base Seed Tape) (fallback : Tag) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    {rQ rD : Nat} (finish : Result → List Seed → Cache Seed Tag →
      RejectPath.Tree (TagWitness.Key Seed) Tag Out rQ rD)
    (tailFlag : Result → List Seed → Bool) (tags : Tags Seed Tag)
    (hf : ∀ result seeds cache, Agrees cache tags → Domain cache seeds star challenge →
      (RejectPath.execute (finish result seeds cache) cache tags).2.2 = tailFlag result seeds)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : Cache Seed Tag)
    (ha : Agrees cache tags) (hd : Domain cache seeds star challenge) :
    (RejectPath.execute (compileThen enc dec base fallback star challenge finish program seeds cache) cache tags).2.2 =
      ((monitor enc dec (oracles (join base tags)) star challenge program seeds).2.hiddenTag ||
        tailFlag (runTable enc (oracles (join base tags)) challenge program seeds).1
          (runTable enc (oracles (join base tags)) challenge program seeds).2) := by
  induction program generalizing seeds cache with
  | done result =>
    simpa only [compileThen,execute_padLeft,monitor,runTable,Bool.false_or] using hf result seeds cache ha hd
  | publicQuery req next ih =>
    let nextCache := exposeSeed cache req.seed (tags (.inl req.seed))
      (tags (.inr (req.seed,false))) (tags (.inr (req.seed,true)))
    have hnA : Agrees nextCache tags := agrees_expose_seed cache tags ha req.seed
    have hnD : Domain nextCache (req.seed::seeds) star challenge :=
      domain_expose_seed cache seeds star challenge hd req.seed _ _ _
    have hans := Reprogram.answer_congr
      (join base (fun key => (nextCache key).getD fallback)) (join base tags) req
      (listed_row nextCache tags fallback base (req.seed::seeds) star challenge hnA hnD req.seed (by simp))
    simp only [compileThen,execute_cast,execute_readSeed req.seed _ cache tags ha]
    change (RejectPath.execute (compileThen enc dec base fallback star challenge finish
      (next (answer (oracles (join base (fun key => (nextCache key).getD fallback))) req))
        (req.seed::seeds) nextCache) nextCache tags).2.2 = _
    rw [hans]
    simpa only [monitor,addPublic,runTable] using
      ih (answer (oracles (join base tags)) req) (req.seed::seeds) nextCache hnA hnD
  | decryptQuery c next ih =>
    have hre := cached_tableOracle enc cache tags fallback base seeds star challenge ha hd c
    have hi := ih (tableOracle enc (oracles (join base tags)) challenge seeds c) seeds cache ha hd
    cases hs : TagWitness.select dec seeds star challenge c with
    | none =>
      simpa only [compileThen,hre,hs,execute_cast,execute_padLeft,monitor,addTag,
        tagSuccess,Bool.false_or,runTable] using hi
    | some pair =>
      rcases pair with ⟨key,guess⟩
      have hu := TagWitness.selected_unexposed dec seeds star challenge c key guess hs
      have hc : cache key = none := by
        by_contra hn
        exact hu ((hd key).mp hn)
      simp only [compileThen,hre,hs,execute_cast,RejectPath.execute,hc,LazyOracle.mark,
        monitor,addTag,tagSuccess,tag_values,runTable,hi,Bool.or_assoc]

end NuSeal.NativeCCA.TagInterpreter
