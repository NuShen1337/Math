import Theoretical.CCA2.Games.NativeCCAInteractionLazy

/-! One persistent lazy oracle across both CCA adversary stages.
The supplied challenge packet is withheld until stage one finishes. It is
then passed to stage two, which excludes exactly that complete packet.
This is the common, keyless table simulator used by the list reduction;
its packet is an input, not generated from the unknown challenge seed.
-/
namespace NuSeal.NativeCCA.TwoStageLazy
open FiniteRealLaw Interaction InteractionLazy

variable {Seed Tape Core Tag Result Out : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

def castBudget {Value R : Type*} {a b : Nat} (h : a = b)
    (tree : LazyOracle.Tree Seed Value R a) : LazyOracle.Tree Seed Value R b := h ▸ tree

omit [DecidableEq Core] [DecidableEq Tag] in
theorem run_cast {Value R : Type*} {a b : Nat} (h : a = b)
    (tree : LazyOracle.Tree Seed Value R a) (cache : LazyOracle.Cache Seed Value)
    (full : Seed → Value) :
    ResidualOracle.runFunction (fun _ _ => false) (castBudget h tree) cache full =
      ResidualOracle.runFunction (fun _ _ => false) tree cache full := by
  cases h
  rfl

def padLeft {Value R : Type*} {a : Nat} (extra : Nat)
    (tree : LazyOracle.Tree Seed Value R a) : LazyOracle.Tree Seed Value R (extra+a) :=
  match tree with
  | .done result => .done result
  | .query key next => castBudget (by omega) (.query key (fun value => padLeft extra (next value)))

omit [DecidableEq Core] [DecidableEq Tag] in
theorem run_padLeft {Value R : Type*} {a : Nat} (extra : Nat)
    (tree : LazyOracle.Tree Seed Value R a) (cache : LazyOracle.Cache Seed Value)
    (full : Seed → Value) :
    ResidualOracle.runFunction (fun _ _ => false) (padLeft extra tree) cache full =
      ResidualOracle.runFunction (fun _ _ => false) tree cache full := by
  induction tree generalizing cache with
  | done result => rfl
  | query key next ih =>
    simp only [padLeft,run_cast,ResidualOracle.runFunction]
    cases hc : cache key with
    | some value => exact ih value cache
    | none => simp only [ih,LazyOracle.mark]

def compileThen (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {r : Nat}
    (finish : Result → List Seed → LazyOracle.Cache Seed (Bundle Tape Tag) →
      LazyOracle.Tree Seed (Bundle Tape Tag) Out r)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : LazyOracle.Cache Seed (Bundle Tape Tag)) :
    LazyOracle.Tree Seed (Bundle Tape Tag) Out (q+r) :=
  match program with
  | .done result => padLeft q (finish result seeds cache)
  | .publicQuery req next => castBudget (by omega) (.query req.seed fun row =>
      compileThen enc fallback challenge finish (next (answer (oracles (fun _ => row)) req))
        (req.seed::seeds) (Function.update cache req.seed (some row)))
  | .decryptQuery c next => compileThen enc fallback challenge finish
      (next (tableOracle enc (cached cache fallback) challenge seeds c)) seeds cache

theorem compileThen_result (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag)
    (challenge : Option (Ciphertext Core Tag)) {r : Nat}
    (finish : Result → List Seed → LazyOracle.Cache Seed (Bundle Tape Tag) →
      LazyOracle.Tree Seed (Bundle Tape Tag) Out r)
    (final : Result → List Seed → Out) (full : Seed → Bundle Tape Tag)
    (hf : ∀ result seeds cache, Agrees cache full → Present cache seeds →
      (ResidualOracle.runFunction (fun _ _ => false) (finish result seeds cache) cache full).1 =
        final result seeds)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : LazyOracle.Cache Seed (Bundle Tape Tag))
    (ha : Agrees cache full) (hp : Present cache seeds) :
    (ResidualOracle.runFunction (fun _ _ => false)
      (compileThen enc fallback challenge finish program seeds cache) cache full).1 =
        final (runTable enc (oracles full) challenge program seeds).1
          (runTable enc (oracles full) challenge program seeds).2 := by
  induction program generalizing seeds cache with
  | done result =>
    simpa only [compileThen,run_padLeft,runTable] using hf result seeds cache ha hp
  | publicQuery req next ih =>
    cases hc : cache req.seed with
    | some row =>
      have hr := ha req.seed row hc
      have hu : Function.update cache req.seed (some row) = cache := by
        rw [← hc,Function.update_eq_self]
      rw [hr] at hu
      simp only [compileThen,run_cast,ResidualOracle.runFunction,hc,hr,hu,reply_projection,runTable]
      apply ih (answer (oracles full) req) (req.seed::seeds) cache ha
      intro seed hm
      rcases List.mem_cons.mp hm with he | hs
      · simpa only [he,hc] using (show (some row : Option (Bundle Tape Tag)) ≠ none by simp)
      · exact hp seed hs
    | none =>
      simp only [compileThen,run_cast,ResidualOracle.runFunction,hc,reply_projection,LazyOracle.mark,runTable]
      exact ih (answer (oracles full) req) (req.seed::seeds)
        (Function.update cache req.seed (some (full req.seed)))
        (agrees_update cache full ha req.seed) (present_update cache seeds hp req.seed (full req.seed))
  | decryptQuery c next ih =>
    simp only [compileThen,runTable,tableOracle_eq enc cache fallback full ha seeds hp challenge c]
    exact ih (tableOracle enc (oracles full) challenge seeds c) seeds cache ha hp

def fixedChallengeRun {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag) (challenge : Ciphertext Core Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    Bool × List Seed :=
  let pre := runTable enc o none first []
  runTable enc o (some challenge) (second pre.1.2 challenge) pre.2

def compileTwoStage {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag) (challenge : Ciphertext Core Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (finish : Bool → List Seed → Out) : LazyOracle.Tree Seed (Bundle Tape Tag) Out (q0+q1) :=
  compileThen enc fallback none
    (fun result seeds cache => compile enc fallback (some challenge) finish
      (second result.2 challenge) seeds cache) first [] LazyOracle.empty

/-- Exact two-stage simulation with a challenge supplied by the reduction.
The first stage never receives it, and the cache is carried into stage two. -/
theorem compileTwoStage_result {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag) (challenge : Ciphertext Core Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (finish : Bool → List Seed → Out) (full : Seed → Bundle Tape Tag) :
    (ResidualOracle.runFunction (fun _ _ => false)
      (compileTwoStage enc fallback challenge first second finish) LazyOracle.empty full).1 =
      finish (fixedChallengeRun enc (oracles full) challenge first second).1
        (fixedChallengeRun enc (oracles full) challenge first second).2 := by
  unfold compileTwoStage fixedChallengeRun
  refine compileThen_result enc fallback none _
    (fun (result : FirstResult State) seeds =>
      finish (runTable enc (oracles full) (some challenge) (second result.2 challenge) seeds).1
        (runTable enc (oracles full) (some challenge) (second result.2 challenge) seeds).2)
    full ?_ first [] LazyOracle.empty ?_ ?_
  · intro result seeds cache ha hp
    exact compile_result enc fallback (some challenge) finish
      (second result.2 challenge) seeds cache full ha hp
  · intro seed row h
    cases h
  · intro seed h
    cases h

/-- An exact output-law certificate for the actual common CCA simulator.
Only q0+q1 row slots are sampled; repeated seeds use the persistent cache. -/
theorem sparse_two_stage_law [Fintype Seed] [Fintype Tape] [Fintype Tag] [Fintype Out]
    {State : Type*} {q0 d0 q1 d1 : Nat}
    (mu : FiniteRealLaw (Bundle Tape Tag)) (enc : Seed → Tape → Core)
    (fallback : Bundle Tape Tag) (challenge : Ciphertext Core Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (finish : Bool → List Seed → Out) :
    (mu.iid (q0+q1)).map (fun tape => (SparseCache.runTape (fun _ _ => false)
      (compileTwoStage enc fallback challenge first second finish) [] tape).1) =
    (ResidualOracle.completion mu (LazyOracle.empty : LazyOracle.Cache Seed (Bundle Tape Tag))).map
      (fun full => finish (fixedChallengeRun enc (oracles full) challenge first second).1
        (fixedChallengeRun enc (oracles full) challenge first second).2) := by
  let tree := compileTwoStage enc fallback challenge first second finish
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
      rw [compileTwoStage_result enc fallback challenge first second finish full]

omit [DecidableEq Seed] in
theorem query_list_length {q d : Nat} (enc : Seed → Tape → Core)
    (o : Oracles Seed Tape Tag) (challenge : Option (Ciphertext Core Tag))
    (program : Program Seed Tape Core Tag Result q d) (seeds : List Seed) :
    (runTable enc o challenge program seeds).2.length ≤ q + seeds.length := by
  induction program generalizing seeds with
  | done result => simp [runTable]
  | publicQuery req next ih =>
    have h := ih (answer o req) (req.seed::seeds)
    simp only [runTable,List.length_cons] at *
    omega
  | decryptQuery c next ih => exact ih (tableOracle enc o challenge seeds c) seeds

omit [DecidableEq Seed] in
theorem two_stage_query_list_length {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (o : Oracles Seed Tape Tag) (challenge : Ciphertext Core Tag)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    (fixedChallengeRun enc o challenge first second).2.length ≤ q0+q1 := by
  have hp := query_list_length enc o none first []
  have hs := query_list_length enc o (some challenge)
    (second (runTable enc o none first []).1.2 challenge) (runTable enc o none first []).2
  simp only [fixedChallengeRun,List.length_nil,Nat.add_zero] at *
  omega

end NuSeal.NativeCCA.TwoStageLazy
