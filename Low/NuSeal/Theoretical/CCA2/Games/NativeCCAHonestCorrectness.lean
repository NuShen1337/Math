import Theoretical.CCA2.Games.NativeCCAQuerySafety
import Theoretical.CCA2.Games.NativeCCAGameGap
import Theoretical.CCA2.Games.NativeCCAReliability

/-! Query-local correctness of the actual honest-challenge table game.
The challenge samples its row privately between stages. That row enters the
randomness cache but not the public seed list used for table decryption.
-/
namespace NuSeal.NativeCCA.HonestCorrectness
open FiniteRealLaw Interaction InteractionLazy TwoStageLazy QuerySafety

variable {Seed Tape Core Tag Result Out : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]

def rowFailure (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (seed : Seed) (row : Bundle Tape Tag) : Bool := decide (dec (enc seed row.1) ≠ some seed)

omit [DecidableEq Core] [DecidableEq Tag] in
theorem safe_query_known (fails : Seed → Bundle Tape Tag → Bool) {q : Nat}
    (key : Seed) (next : Bundle Tape Tag → LazyOracle.Tree Seed (Bundle Tape Tag) Out q)
    (cache : LazyOracle.Cache Seed (Bundle Tape Tag)) (full : Seed → Bundle Tape Tag)
    (ha : Agrees cache full) :
    Safe fails (.query key next) cache full ↔ fails key (full key) = false ∧
      Safe fails (next (full key)) (Function.update cache key (some (full key))) full := by
  cases hc : cache key with
  | none => simp only [Safe,hc]
  | some row =>
    have hr := ha key row hc
    have hu : Function.update cache key (some row) = cache := by rw [← hc,Function.update_eq_self]
    rw [hr] at hu
    simp only [Safe,hc,hr,hu]

/-- Every actual public row check is covered by row safety of the compiled
execution. The continuation can itself make private or public oracle queries. -/
theorem compileThen_checked (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (fallback : Bundle Tape Tag) (star : Seed) (challenge : Option (Ciphertext Core Tag))
    {r : Nat} (finish : Result → List Seed → LazyOracle.Cache Seed (Bundle Tape Tag) →
      LazyOracle.Tree Seed (Bundle Tape Tag) Out r)
    (P : Result → List Seed → Prop) (full : Seed → Bundle Tape Tag)
    (hf : ∀ result seeds cache, Agrees cache full → Present cache seeds →
      Safe (rowFailure enc dec) (finish result seeds cache) cache full → P result seeds)
    {q d : Nat} (program : Program Seed Tape Core Tag Result q d)
    (seeds : List Seed) (cache : LazyOracle.Cache Seed (Bundle Tape Tag))
    (ha : Agrees cache full) (hp : Present cache seeds)
    (hs : Safe (rowFailure enc dec) (compileThen enc fallback challenge finish program seeds cache) cache full) :
    (monitor enc dec (oracles full) star challenge program seeds).2.correctness = false ∧
      P (runTable enc (oracles full) challenge program seeds).1
        (runTable enc (oracles full) challenge program seeds).2 := by
  induction program generalizing seeds cache with
  | done result =>
    have h : Safe (rowFailure enc dec) (finish result seeds cache) cache full := by
      simpa only [compileThen,safe_padLeft] using hs
    exact ⟨rfl,hf result seeds cache ha hp h⟩
  | publicQuery req next ih =>
    simp only [compileThen,safe_cast] at hs
    have hh := (safe_query_known (rowFailure enc dec) req.seed _ cache full ha).mp hs
    simp only [reply_projection] at hh
    have hi := ih (answer (oracles full) req) (req.seed::seeds)
      (Function.update cache req.seed (some (full req.seed)))
      (agrees_update cache full ha req.seed) (present_update cache seeds hp req.seed (full req.seed)) hh.2
    have hc : decide (dec (enc req.seed ((oracles full).coins req.seed)) ≠ some req.seed) = false := hh.1
    simpa only [monitor,addPublic,runTable,hc,Bool.false_or] using hi
  | decryptQuery c next ih =>
    simp only [compileThen,tableOracle_eq enc cache fallback full ha seeds hp challenge c] at hs
    simpa only [monitor,addTag,runTable] using
      ih (tableOracle enc (oracles full) challenge seeds c) seeds cache ha hp hs

def compileHonest {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (fallback : Bundle Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    LazyOracle.Tree Seed (Bundle Tape Tag) Unit (q0+q1+1) :=
  castBudget (by omega) (compileThen enc fallback none
    (fun result seeds cache => .query star fun row =>
      let challenge := encrypt enc (oracles (fun _ => row)) star (chosen branch result.1)
      compileThen enc fallback (some challenge) (r := 0) (fun _ _ _ => .done ())
        (second result.2 challenge) seeds (Function.update cache star (some row)))
    first [] LazyOracle.empty)

/-- Private challenge sampling does not register its seed as a public query.
All monitored public correctness failures are nevertheless covered by the
same q0+q1+1-query tree's row-safety event. -/
theorem safe_honest_monitor {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (fallback : Bundle Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (full : Seed → Bundle Tape Tag)
    (hs : Safe (rowFailure enc dec) (compileHonest enc fallback star branch first second)
      LazyOracle.empty full) :
    (monitorCCA enc dec (oracles full) star branch first second).2.correctness = false := by
  simp only [compileHonest,safe_cast] at hs
  let P : FirstResult _ → List Seed → Prop := fun result seeds =>
    let challenge := encrypt enc (oracles full) star (chosen branch result.1)
    (monitor enc dec (oracles full) star (some challenge) (second result.2 challenge) seeds).2.correctness = false
  have hh := compileThen_checked enc dec fallback star none _ P full
    (fun result seeds cache ha hp hsafe => ?_) first [] LazyOracle.empty
    (by intro seed row h; cases h) (by intro seed h; cases h) hs
  · simp only [monitorCCA,merge,Bool.or_eq_false_iff]
    exact hh
  · have hq := (safe_query_known (rowFailure enc dec) star _ cache full ha).mp hsafe
    have hag := agrees_update cache full ha star
    have hpr : Present (Function.update cache star (some (full star))) seeds := by
      intro seed hm
      exact present_update cache seeds hp star (full star) seed (List.mem_cons_of_mem star hm)
    have hc : encrypt enc (oracles (fun _ => full star)) star (chosen branch result.1) =
        encrypt enc (oracles full) star (chosen branch result.1) := rfl
    simp only [hc] at hq
    have ht := compileThen_checked enc dec fallback star
      (some (encrypt enc (oracles full) star (chosen branch result.1)))
      (r := 0) (fun _ _ _ => LazyOracle.Tree.done ()) (fun _ _ => True) full
      (by intros; trivial) (second result.2 (encrypt enc (oracles full) star (chosen branch result.1)))
      seeds (Function.update cache star (some (full star))) hag hpr hq.2
    exact ht.1

omit [DecidableEq Core] [DecidableEq Tag] in
theorem row_failure_probability [Fintype Tape] [Fintype Tag] [Nonempty Tape] [Nonempty Tag]
    (enc : Seed → Tape → Core) (dec : Core → Option Seed) (seed : Seed) :
    (uniform (Bundle Tape Tag)).prob (fun row => rowFailure enc dec seed row = true) =
      (uniform Tape).prob (fun tape => dec (enc seed tape) ≠ some seed) := by
  have hu : (uniform (Bundle Tape Tag)).map (fun row => row.1) = uniform Tape := by
    apply eq_of_expect_eq
    intro test
    rw [uniform_prod]
    simp only [expect_map,expect_joint,expect_const]
  have h := congrArg (fun law : FiniteRealLaw Tape =>
    law.prob (fun tape => dec (enc seed tape) ≠ some seed)) hu
  rw [prob_map] at h
  simpa only [rowFailure,decide_eq_true_eq] using h

/-- Actual two-stage monitor bound. The only probabilistic premise is the
one-seed honest error under the actual uniform encryption tape. There is no
assumption about conditional transcript errors or all possible seeds at once. -/
theorem actual_correctness_probability_le [Fintype Seed] [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag] {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (fallback : Bundle Tape Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ seed, (uniform Tape).prob (fun tape => dec (enc seed tape) ≠ some seed) ≤ delta) :
    (uniform (Seed → Bundle Tape Tag)).prob (fun full =>
      (monitorCCA enc dec (oracles full) star branch first second).2.correctness = true) ≤
      ((q0+q1+1 : Nat) : ℝ) * delta := by
  have hr : ∀ seed, (uniform (Bundle Tape Tag)).prob
      (fun row => rowFailure enc dec seed row = true) ≤ delta := by
    intro seed
    rw [row_failure_probability]
    exact hone seed
  have h := unsafe_probability_le (uniform (Bundle Tape Tag)) (rowFailure enc dec)
    delta hdelta hr (compileHonest enc fallback star branch first second) LazyOracle.empty
    (LazyOracle.empty_good _)
  rw [ChallengeCoupling.completion_uniform_empty] at h
  apply le_trans (b := (uniform (Seed → Bundle Tape Tag)).prob (fun full =>
    ¬ Safe (rowFailure enc dec) (compileHonest enc fallback star branch first second) LazyOracle.empty full))
  · apply prob_mono
    intro full hbad hsafe
    have he := safe_honest_monitor enc dec fallback star branch first second full hsafe
    rw [hbad] at he
    cases he
  · exact h

theorem uniform_word_failure {Coin BitCore : Type*} [Fintype Coin] [Nonempty Coin]
    {ell : Nat} (enc : Bool → Coin → BitCore) (dec : BitCore → Option Bool)
    (delta : ℝ) (hbit : ∀ bit,
      (uniform Coin).prob (fun tape => dec (enc bit tape) ≠ some bit) ≤ delta)
    (seed : Word ell) :
    (uniform (Fin ell → Coin)).prob
      (fun tape => decodeWord dec (encryptWord enc seed tape) ≠ some seed) ≤ (ell : ℝ)*delta := by
  apply word_failure_bound (uniform (Fin ell → Coin)) enc dec seed (fun tape => tape) delta
  intro i
  rw [uniform_pi,independent_coordinate_probability (fun _ : Fin ell => uniform Coin) i
    (fun tape => dec (enc (seed i) tape) ≠ some (seed i))]
  exact hbit (seed i)

/-- The quantitative query-local target for actual word encryption and the
actual two-stage monitor, with no union over all 2^ell possible seeds.
Instantiating hbit with a native raw-tape decoder law is an explicit adapter
obligation, not supplied by this generic theorem. -/
theorem word_monitor_probability_le {Coin BitCore : Type*}
    [Fintype Coin] [Nonempty Coin] [DecidableEq BitCore]
    [Fintype Tag] [Nonempty Tag] {ell : Nat} {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Bool → Coin → BitCore) (dec : BitCore → Option Bool)
    (fallback : Bundle (Fin ell → Coin) Tag) (star : Word ell) (branch : Bool)
    (first : Program (Word ell) (Fin ell → Coin) (Fin ell → BitCore) Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext (Fin ell → BitCore) Tag →
      Program (Word ell) (Fin ell → Coin) (Fin ell → BitCore) Tag Bool q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hbit : ∀ bit, (uniform Coin).prob (fun tape => dec (enc bit tape) ≠ some bit) ≤ delta) :
    (uniform (Word ell → Bundle (Fin ell → Coin) Tag)).prob (fun full =>
      (monitorCCA (encryptWord enc) (decodeWord dec) (oracles full) star branch first second).2.correctness = true) ≤
      ((q0+q1+1 : Nat) : ℝ) * ell * delta := by
  have h := actual_correctness_probability_le (encryptWord enc) (decodeWord dec)
    fallback star branch first second ((ell : ℝ)*delta) (by positivity)
    (uniform_word_failure enc dec delta hbit)
  simpa only [mul_assoc] using h

/-- The concrete CCA game gap with its actual correctness terms discharged.
Only the actual hidden-tag event probabilities remain on the right-hand side. -/
theorem cca_gap_with_query_local_correctness [Fintype Seed] [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag] {State : Type*} {q0 d0 q1 d1 : Nat}
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (fallback : Bundle Tape Tag) (star : Seed)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ seed, (uniform Tape).prob (fun tape => dec (enc seed tape) ≠ some seed) ≤ delta) :
    |(GameGap.realProbability enc dec star true first second -
      GameGap.realProbability enc dec star false first second)/2| ≤
      GameGap.hitProbability enc star first second + ((q0+q1+1 : Nat) : ℝ)*delta +
      ((uniform (Seed → Bundle Tape Tag)).prob (fun full =>
        (monitorCCA enc dec (oracles full) star false first second).2.hiddenTag = true) +
       (uniform (Seed → Bundle Tape Tag)).prob (fun full =>
        (monitorCCA enc dec (oracles full) star true first second).2.hiddenTag = true))/2 := by
  have h := GameGap.cca_gap_to_actual_events enc dec star first second
  have hb0 := GameGap.bad_probability_le_separate enc dec star false first second
  have hb1 := GameGap.bad_probability_le_separate enc dec star true first second
  have hc0 := actual_correctness_probability_le enc dec fallback star false first second delta hdelta hone
  have hc1 := actual_correctness_probability_le enc dec fallback star true first second delta hdelta hone
  linarith

end NuSeal.NativeCCA.HonestCorrectness
