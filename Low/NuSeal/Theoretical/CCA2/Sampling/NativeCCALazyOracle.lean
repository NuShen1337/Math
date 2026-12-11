import Theoretical.CCA2.Games.NativeCCAProbability
import Theoretical.Transfer.FiniteSequentialLaw

/-! Stateful lazy sampling with adaptive queries and a real bad-event flag.

Repeated queries reuse the cached value. A fresh query samples its own law;
the next query may depend on every earlier reply. The failure bound is proved
for this execution, not assumed as a conditional probability on a transcript.
The finite function cache is a semantic representation. Its bounded-table
NAND implementation and the full CCA game connection are separate obligations.
-/
namespace NuSeal.NativeCCA.LazyOracle
open FiniteRealLaw

abbrev Cache (Key Value : Type*) := Key → Option Value
abbrev Outcome (Key Value Result : Type*) := Result × Cache Key Value × Bool

universe u v w
inductive Tree (Key : Type u) (Value : Type v) (Result : Type w) : Nat → Type (max u v w) where
  | done {budget : Nat} (result : Result) : Tree Key Value Result budget
  | query {budget : Nat} (key : Key) (next : Value → Tree Key Value Result budget) :
      Tree Key Value Result (budget+1)

def empty {Key Value : Type*} : Cache Key Value := fun _ => none

def mark {Key Value Result : Type*} (bad : Bool)
    (out : Outcome Key Value Result) : Outcome Key Value Result :=
  (out.1, out.2.1, bad || out.2.2)

variable {Key Value Result : Type*}
  [Fintype Key] [DecidableEq Key] [Fintype Value] [Fintype Result]

noncomputable def run (draw : Key → FiniteRealLaw Value) (fails : Key → Value → Bool)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value) :
    FiniteRealLaw (Outcome Key Value Result) :=
  match tree with
  | .done result => pure (result,cache,false)
  | .query key next =>
    match cache key with
    | some value => run draw fails (next value) cache
    | none => (draw key).bind fun value =>
        (run draw fails (next value) (Function.update cache key (some value))).map
          (mark (fails key value))

def failed (out : Outcome Key Value Result) : Prop := out.2.2 = true

theorem prob_bind {A B : Type*} [Fintype A] [Fintype B]
    (mu : FiniteRealLaw A) (kernel : A → FiniteRealLaw B) (event : B → Prop) :
    (mu.bind kernel).prob event = mu.expect (fun a => (kernel a).prob event) := by
  simp only [FiniteRealLaw.prob, expect_bind]

theorem prob_mark_le (mu : FiniteRealLaw (Outcome Key Value Result)) (bad : Bool) :
    (mu.map (mark bad)).prob failed ≤ (if bad then 1 else 0) + mu.prob failed := by
  rw [prob_map]
  cases bad with
  | false =>
    change mu.prob failed ≤ (0:ℝ)+mu.prob failed
    simp only [zero_add, le_refl]
  | true =>
    have hp := mu.prob_nonneg failed
    have ht : mu.prob (fun _ => True) = 1 := by
      simp [FiniteRealLaw.prob, indicator, expect, mu.total]
    simpa [mark, failed, ht] using (show (1:ℝ) ≤ 1+mu.prob failed by linarith)

/-- At most one fresh failure per query: the actual lazy execution, including
adaptive next queries and cache hits, has error at most budget * delta. -/
theorem failure_probability_le
    (draw : Key → FiniteRealLaw Value) (fails : Key → Value → Bool)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ key, (draw key).prob (fun value => fails key value = true) ≤ delta)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value) :
    (run draw fails tree cache).prob failed ≤ (budget : ℝ)*delta := by
  induction tree generalizing cache with
  | done result =>
    simp only [run, FiniteRealLaw.prob, expect_pure, failed, indicator]
    simp only [Bool.false_eq_true, ↓reduceIte]
    positivity
  | @query n key next ih =>
    cases hc : cache key with
    | some value =>
      simpa only [run, hc, Nat.cast_add, Nat.cast_one] using
        (ih value cache).trans (show (n:ℝ)*delta ≤ ((n:ℝ)+1)*delta by nlinarith)
    | none =>
      simp only [run, hc, prob_bind]
      calc
        _ ≤ (draw key).expect (fun value =>
            (if fails key value then 1 else 0) + (n:ℝ)*delta) := by
          apply expect_mono
          intro value
          exact (prob_mark_le _ _).trans
            (add_le_add (le_refl _) (ih value (Function.update cache key (some value))))
        _ = (draw key).prob (fun value => fails key value = true) + (n:ℝ)*delta := by
          rw [expect_add, expect_const]
          unfold FiniteRealLaw.prob
          congr 1
          apply expect_congr
          intro value
          cases hv : fails key value <;> simp [indicator, hv]
        _ ≤ ((n+1:Nat):ℝ)*delta := by
          have h := hone key
          push_cast
          nlinarith

/-- One reserved value per potential query. Cache hits ignore their reserved
slot; they do not change the public answer. This avoids any exponential table. -/
def runTape (fails : Key → Value → Bool) {budget : Nat}
    (tree : Tree Key Value Result budget) (cache : Cache Key Value)
    (tape : Fin budget → Value) : Outcome Key Value Result :=
  match tree with
  | .done result => (result,cache,false)
  | .query key next =>
    match cache key with
    | some value => runTape fails (next value) cache (fun i => tape i.succ)
    | none => mark (fails key (tape 0))
        (runTape fails (next (tape 0)) (Function.update cache key (some (tape 0)))
          (fun i => tape i.succ))

/-- Equality of complete result/cache/flag laws, including repeated queries
and unused tape slots. This theorem is not merely equality of success rates. -/
theorem runTape_law (mu : FiniteRealLaw Value) (fails : Key → Value → Bool)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value) :
    (mu.iid budget).map (runTape fails tree cache) = run (fun _ => mu) fails tree cache := by
  induction tree generalizing cache with
  | done result =>
    apply eq_of_expect_eq
    intro test
    simp only [expect_map, runTape, run, expect_pure, expect_const]
  | @query n key next ih =>
    apply eq_of_expect_eq
    intro test
    rw [expect_map]
    change (independent (fun _ : Fin (n+1) => mu)).expect _ = _
    rw [independent_cons, expect_bind]
    simp only [expect_map]
    cases hc : cache key with
    | some value =>
      simp only [runTape, hc, run, Fin.cons_succ, expect_const]
      have hi := congrArg (fun law : FiniteRealLaw (Outcome Key Value Result) => law.expect test)
        (ih value cache)
      simpa only [expect_map, expect_const, FiniteRealLaw.iid] using hi
    | none =>
      simp only [runTape, hc, Fin.cons_zero, Fin.cons_succ, run, expect_bind, expect_map]
      apply expect_congr
      intro value
      have hi := congrArg
        (fun law : FiniteRealLaw (Outcome Key Value Result) => law.expect (fun out => test (mark (fails key value) out)))
        (ih value (Function.update cache key (some value)))
      simpa only [expect_map, FiniteRealLaw.iid] using hi

def GoodCache (fails : Key → Value → Bool) (cache : Cache Key Value) : Prop :=
  ∀ key value, cache key = some value → fails key value = false

omit [Fintype Key] [DecidableEq Key] [Fintype Value] in
theorem empty_good (fails : Key → Value → Bool) : GoodCache fails empty := by
  intro key value h
  simp [empty] at h

omit [Fintype Key] [Fintype Value] in
theorem update_good (fails : Key → Value → Bool) (cache : Cache Key Value)
    (h : GoodCache fails cache) (key : Key) (value : Value)
    (hv : fails key value = false) :
    GoodCache fails (Function.update cache key (some value)) := by
  intro k v hx
  by_cases hk : k = key
  · subst k
    simp [Function.update] at hx
    subst v
    exact hv
  · have hx' : cache k = some v := by simpa [Function.update, hk] using hx
    exact h k v hx'

/- On every raw tape, the flag accounts for all bad values inserted into
the table. This supplies the local correctness invariant for table decoding. -/
omit [Fintype Key] [Fintype Value] [Fintype Result] in
theorem good_final_cache (fails : Key → Value → Bool) {budget : Nat}
    (tree : Tree Key Value Result budget) (cache : Cache Key Value)
    (tape : Fin budget → Value) (hcache : GoodCache fails cache)
    (hflag : (runTape fails tree cache tape).2.2 = false) :
    GoodCache fails (runTape fails tree cache tape).2.1 := by
  induction tree generalizing cache with
  | done result => exact hcache
  | query key next ih =>
    cases hc : cache key with
    | some value =>
      simpa only [runTape,hc] using
        ih value cache (fun i => tape i.succ) hcache (by simpa [runTape,hc] using hflag)
    | none =>
      have hh : fails key (tape 0) = false ∧
          (runTape fails (next (tape 0)) (Function.update cache key (some (tape 0)))
            (fun i => tape i.succ)).2.2 = false := by
        simpa [runTape,hc,mark] using hflag
      simpa only [runTape,hc,mark] using
        ih (tape 0) (Function.update cache key (some (tape 0))) (fun i => tape i.succ)
          (update_good fails cache hcache key (tape 0) hh.1) hh.2

/-- Actual fixed-tape execution, not a postulated transcript inequality. -/
theorem raw_tape_failure_probability_le
    (mu : FiniteRealLaw Value) (fails : Key → Value → Bool)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ key, mu.prob (fun value => fails key value = true) ≤ delta)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value) :
    (mu.iid budget).prob (fun tape => (runTape fails tree cache tape).2.2 = true) ≤
      (budget:ℝ)*delta := by
  have h := failure_probability_le (fun _ => mu) fails delta hdelta hone tree cache
  rw [← runTape_law mu fails tree cache] at h
  simpa only [prob_map, failed] using h

/-- Every cached entry is correct except with the query-bounded error. The
event concerns the final actual cache, not all possible random-function keys. -/
theorem cache_failure_probability_le
    (mu : FiniteRealLaw Value) (fails : Key → Value → Bool)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ key, mu.prob (fun value => fails key value = true) ≤ delta)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value)
    (hcache : GoodCache fails cache) :
    (mu.iid budget).prob (fun tape => ¬ GoodCache fails (runTape fails tree cache tape).2.1) ≤
      (budget:ℝ)*delta := by
  apply le_trans (b := (mu.iid budget).prob
    (fun tape => (runTape fails tree cache tape).2.2 = true))
  · apply prob_mono
    intro tape hbad
    cases hf : (runTape fails tree cache tape).2.2 with
    | false => exact (hbad (good_final_cache fails tree cache tape hcache hf)).elim
    | true => rfl
  · exact raw_tape_failure_probability_le mu fails delta hdelta hone tree cache

end NuSeal.NativeCCA.LazyOracle
