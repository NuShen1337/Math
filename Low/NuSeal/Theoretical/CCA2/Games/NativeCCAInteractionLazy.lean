import Theoretical.CCA2.Games.NativeCCAInteraction
import Theoretical.CCA2.Implementation.NativeCCASparseCache
import MathlibImports

/-! Semantic compilation of the concrete public simulator into the verified
lazy/sparse oracle. Each public seed encounter requests one trusted full row;
only the requested projection is returned to the adversary continuation.
The secret decoder and target seed are absent from this compiler's interface.
Native circuit encoding and size bounds are separate from this tree semantics.
-/
namespace NuSeal.NativeCCA.InteractionLazy
open FiniteRealLaw Interaction

abbrev Bundle (Tape Tag : Type*) := Tape × Tag × Bool × (Bool → Tag)

def oracles {Seed Tape Tag : Type*} (full : Seed → Bundle Tape Tag) : Oracles Seed Tape Tag :=
  ⟨fun seed => (full seed).1,fun seed => (full seed).2.1,
    fun seed => (full seed).2.2.1,fun seed masked => (full seed).2.2.2 masked⟩

def cached {Seed Tape Tag : Type*} (cache : LazyOracle.Cache Seed (Bundle Tape Tag))
    (fallback : Bundle Tape Tag) : Oracles Seed Tape Tag :=
  oracles (fun seed => (cache seed).getD fallback)

def Agrees {Seed Value : Type*} (cache : LazyOracle.Cache Seed Value) (full : Seed → Value) : Prop :=
  ∀ seed value, cache seed = some value → value = full seed

def Present {Seed Value : Type*} (cache : LazyOracle.Cache Seed Value) (seeds : List Seed) : Prop :=
  ∀ seed ∈ seeds, cache seed ≠ none

variable {Seed Tape Core Tag Result Out : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

omit [DecidableEq Core] [DecidableEq Tag] in
theorem agrees_update {Value : Type*} (cache : LazyOracle.Cache Seed Value)
    (full : Seed → Value) (h : Agrees cache full) (seed : Seed) :
    Agrees (Function.update cache seed (some (full seed))) full := by
  intro key value hv
  by_cases hk : key = seed
  · subst key
    simpa using hv.symm
  · exact h key value (by simpa [Function.update,hk] using hv)

omit [DecidableEq Core] [DecidableEq Tag] in
theorem present_update {Value : Type*} (cache : LazyOracle.Cache Seed Value)
    (seeds : List Seed) (h : Present cache seeds) (seed : Seed) (value : Value) :
    Present (Function.update cache seed (some value)) (seed::seeds) := by
  intro key hm
  by_cases hk : key = seed
  · subst key
    simp
  · have hmem : key ∈ seeds := (List.mem_cons.mp hm).resolve_left hk
    simpa [Function.update,hk] using h key hmem

omit [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag] in
theorem cached_value (cache : LazyOracle.Cache Seed (Bundle Tape Tag))
    (fallback : Bundle Tape Tag) (full : Seed → Bundle Tape Tag)
    (ha : Agrees cache full) (seeds : List Seed) (hp : Present cache seeds)
    (seed : Seed) (hs : seed ∈ seeds) : (cache seed).getD fallback = full seed := by
  cases hc : cache seed with
  | none => exact (hp seed hs hc).elim
  | some row => exact ha seed row hc

omit [DecidableEq Seed] in
theorem tableOracle_eq (enc : Seed → Tape → Core) (cache : LazyOracle.Cache Seed (Bundle Tape Tag))
    (fallback : Bundle Tape Tag) (full : Seed → Bundle Tape Tag)
    (ha : Agrees cache full) (seeds : List Seed) (hp : Present cache seeds)
    (challenge : Option (Ciphertext Core Tag)) (c : Ciphertext Core Tag) :
    tableOracle enc (cached cache fallback) challenge seeds c =
      tableOracle enc (oracles full) challenge seeds c := by
  have hrow := cached_value cache fallback full ha seeds hp
  have hf : seeds.find? (matchesCipher enc (cached cache fallback) c) =
      seeds.find? (matchesCipher enc (oracles full) c) := by
    apply List.find?_congr
    intro seed hs
    simp only [matchesCipher,cached,oracles,hrow seed hs]
    congr 1
  have ht : tableDecrypt enc (cached cache fallback) seeds c =
      tableDecrypt enc (oracles full) seeds c := by
    unfold tableDecrypt
    rw [hf]
    cases hx : seeds.find? (matchesCipher enc (oracles full) c) with
    | none => rfl
    | some seed =>
      have hs := List.mem_of_find?_eq_some hx
      simp only [Option.map_some,cached,oracles,hrow seed hs]
  unfold tableOracle
  rw [ht]

def compile (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) (finish : Result → List Seed → Out)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : LazyOracle.Cache Seed (Bundle Tape Tag)) :
    LazyOracle.Tree Seed (Bundle Tape Tag) Out q :=
  match program with
  | .done result => .done (finish result seeds)
  | .publicQuery req next => .query req.seed fun row =>
    compile enc fallback challenge finish (next (answer (oracles (fun _ => row)) req))
      (req.seed::seeds) (Function.update cache req.seed (some row))
  | .decryptQuery c next =>
    compile enc fallback challenge finish
      (next (tableOracle enc (cached cache fallback) challenge seeds c)) seeds cache

omit [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag] in
theorem reply_projection (full : Seed → Bundle Tape Tag) (req : Request Seed) :
    answer (oracles (fun _ => full req.seed)) req = answer (oracles full) req := by
  cases req <;> rfl

/-- Pointwise refinement for arbitrary full functions and matching initial
caches. The compiler returns exactly the concrete table interpreter result.
No oracle-distribution or correctness assumption is used in this equality. -/
theorem compile_result (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) (finish : Result → List Seed → Out)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : LazyOracle.Cache Seed (Bundle Tape Tag))
    (full : Seed → Bundle Tape Tag) (ha : Agrees cache full) (hp : Present cache seeds) :
    (ResidualOracle.runFunction (fun _ _ => false)
      (compile enc fallback challenge finish program seeds cache) cache full).1 =
        finish (runTable enc (oracles full) challenge program seeds).1
          (runTable enc (oracles full) challenge program seeds).2 := by
  induction program generalizing seeds cache with
  | done result => rfl
  | publicQuery req next ih =>
    cases hc : cache req.seed with
    | some row =>
      have hr := ha req.seed row hc
      have hu : Function.update cache req.seed (some row) = cache := by
        rw [← hc,Function.update_eq_self]
      rw [hr] at hu
      simp only [compile,ResidualOracle.runFunction,hc,hr,hu,reply_projection,runTable]
      apply ih (answer (oracles full) req) (req.seed::seeds) cache ha
      intro seed hm
      rcases List.mem_cons.mp hm with he | hs
      · simpa only [he,hc] using (show (some row : Option (Bundle Tape Tag)) ≠ none by simp)
      · exact hp seed hs
    | none =>
      simp only [compile,ResidualOracle.runFunction,hc,reply_projection,LazyOracle.mark,runTable]
      exact ih (answer (oracles full) req) (req.seed::seeds)
        (Function.update cache req.seed (some (full req.seed)))
        (agrees_update cache full ha req.seed) (present_update cache seeds hp req.seed (full req.seed))
  | decryptQuery c next ih =>
    simp only [compile,runTable,tableOracle_eq enc cache fallback full ha seeds hp challenge c]
    exact ih (tableOracle enc (oracles full) challenge seeds c) seeds cache ha hp

/-- The concrete phase simulator has exactly the law of a sparse execution
using only q independent row slots. The full-function side is mathematical;
the left side stores only encountered rows and reuses repeats. -/
theorem sparse_phase_law [Fintype Seed] [Fintype Tape] [Fintype Tag] [Fintype Out]
    (mu : FiniteRealLaw (Bundle Tape Tag)) (enc : Seed → Tape → Core)
    (fallback : Bundle Tape Tag) (challenge : Option (Ciphertext Core Tag))
    (finish : Result → List Seed → Out) {q d : Nat}
    (program : Program Seed Tape Core Tag Result q d) :
    (mu.iid q).map (fun tape => (SparseCache.runTape (fun _ _ => false)
      (compile enc fallback challenge finish program [] LazyOracle.empty) [] tape).1) =
    (ResidualOracle.completion mu (LazyOracle.empty : LazyOracle.Cache Seed (Bundle Tape Tag))).map
      (fun full => finish (runTable enc (oracles full) challenge program []).1
        (runTable enc (oracles full) challenge program []).2) := by
  let tree := compile enc fallback challenge finish program [] LazyOracle.empty
  have hs := congrArg (fun law : FiniteRealLaw (LazyOracle.Outcome Seed (Bundle Tape Tag) Out) =>
    law.map Prod.fst) (SparseCache.complete_output_law mu (fun _ _ => false) tree [])
  have he := congrArg (fun law : FiniteRealLaw (LazyOracle.Outcome Seed (Bundle Tape Tag) Out) =>
    law.map Prod.fst) (ResidualOracle.eager_lazy_output mu (fun _ _ => false) tree LazyOracle.empty)
  apply eq_of_expect_eq
  intro test
  have hs' := congrArg (fun law : FiniteRealLaw Out => law.expect test) hs
  have he' := congrArg (fun law : FiniteRealLaw Out => law.expect test) he
  simp only [expect_map,SparseCache.view,SparseCache.lookup] at hs'
  simp only [expect_map] at he'
  rw [expect_map,expect_map]
  calc
    _ = (LazyOracle.run (fun _ => mu) (fun _ _ => false) tree LazyOracle.empty).expect
        (fun out => test out.1) := hs'
    _ = (ResidualOracle.completion mu LazyOracle.empty).expect
        (fun full => test (ResidualOracle.runFunction (fun _ _ => false) tree LazyOracle.empty full).1) := he'.symm
    _ = _ := by
      apply expect_congr
      intro full
      rw [compile_result enc fallback challenge finish program [] LazyOracle.empty full
        (by intro seed row h; cases h) (by intro seed h; cases h)]

end NuSeal.NativeCCA.InteractionLazy
