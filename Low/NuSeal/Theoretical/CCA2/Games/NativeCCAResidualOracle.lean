import Theoretical.CCA2.Sampling.NativeCCALazyOracle

/-! Exact eager/lazy correspondence including the unqueried oracle rows.

The full function is a semantic device only. An adaptive execution observes
its queried rows; after that execution, the residual law fills cached rows
with their stored values and independently samples every remaining row.
No conditional independence of a transcript is assumed.
-/
namespace NuSeal.NativeCCA.ResidualOracle
open FiniteRealLaw LazyOracle

def fill {Key Value : Type*} (cache : Cache Key Value) (raw : Key → Value) : Key → Value :=
  fun key => (cache key).getD (raw key)

variable {Key Value Result : Type*} [Fintype Key] [DecidableEq Key]
  [Fintype Value] [Fintype Result]

noncomputable def completion (mu : FiniteRealLaw Value) (cache : Cache Key Value) :
    FiniteRealLaw (Key → Value) :=
  (independent (fun _ : Key => mu)).map (fill cache)

omit [Fintype Key] [Fintype Value] [Fintype Result] in
theorem fill_update (cache : Cache Key Value) (key : Key) (value : Value)
    (raw : Key → Value) (hfresh : cache key = none) :
    fill cache (Function.update raw key value) =
      fill (Function.update cache key (some value)) raw := by
  funext k
  by_cases h : k = key
  · subst k
    simp [fill, hfresh]
  · simp [fill, Function.update, h]

omit [Fintype Key] [Fintype Value] [Fintype Result] in
theorem fill_updated_at (cache : Cache Key Value) (key : Key) (value : Value)
    (raw : Key → Value) :
    fill (Function.update cache key (some value)) raw key = value := by
  simp [fill]

omit [Fintype Result] in
theorem reveal_one (mu : FiniteRealLaw Value) (cache : Cache Key Value)
    (key : Key) (hfresh : cache key = none) (test : Value → (Key → Value) → ℝ) :
    (completion mu cache).expect (fun full => test (full key) full) =
      mu.expect (fun value =>
        (completion mu (Function.update cache key (some value))).expect (test value)) := by
  simp only [completion, expect_map]
  have h := OrientedSampler.Experiment.independent_resample_coordinate mu key
    (fun full => test (fill cache full key) (fill cache full))
  rw [← h]
  simp_rw [fill_update cache key _ _ hfresh, fill_updated_at]

omit [Fintype Result] in
theorem fresh_marginal (mu : FiniteRealLaw Value) (cache : Cache Key Value)
    (key : Key) (hfresh : cache key = none) :
    (completion mu cache).map (fun full => full key) = mu := by
  apply eq_of_expect_eq
  intro test
  rw [expect_map]
  have h := reveal_one mu cache key hfresh (fun value _ => test value)
  simpa only [expect_const] using h

/-- Deterministic execution against an already sampled full function. Cache
hits use the stored value; fresh accesses also set the same failure flag. -/
def runFunction (fails : Key → Value → Bool) {budget : Nat}
    (tree : Tree Key Value Result budget) (cache : Cache Key Value)
    (full : Key → Value) : Outcome Key Value Result :=
  match tree with
  | .done result => (result,cache,false)
  | .query key next =>
    match cache key with
    | some value => runFunction fails (next value) cache full
    | none => mark (fails key (full key))
        (runFunction fails (next (full key)) (Function.update cache key (some (full key))) full)

/-- Strong eager/lazy theorem: retain the entire function on both sides.
It proves the residual distribution after adaptive access, not just equality
of the final output bit. Repeated accesses and arbitrary initial caches work. -/
theorem eager_lazy_joint (mu : FiniteRealLaw Value) (fails : Key → Value → Bool)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value) :
    (completion mu cache).map (fun full => (runFunction fails tree cache full,full)) =
      (run (fun _ => mu) fails tree cache).joint (fun out => completion mu out.2.1) := by
  induction tree generalizing cache with
  | done result =>
    apply eq_of_expect_eq
    intro test
    simp only [expect_map, runFunction, run, expect_joint, expect_pure]
  | @query n key next ih =>
    cases hc : cache key with
    | some value =>
      simpa only [runFunction, run, hc] using ih value cache
    | none =>
      apply eq_of_expect_eq
      intro test
      rw [expect_map]
      simp only [runFunction, hc]
      rw [reveal_one mu cache key hc (fun value full =>
        test (mark (fails key value)
          (runFunction fails (next value) (Function.update cache key (some value)) full),full))]
      simp only [run, hc, expect_joint, expect_bind, expect_map]
      apply expect_congr
      intro value
      have h := congrArg (fun law : FiniteRealLaw (Outcome Key Value Result × (Key → Value)) =>
        law.expect (fun pair => test (mark (fails key value) pair.1,pair.2)))
        (ih value (Function.update cache key (some value)))
      simpa only [expect_map, expect_joint, mark] using h

theorem eager_lazy_output (mu : FiniteRealLaw Value) (fails : Key → Value → Bool)
    {budget : Nat} (tree : Tree Key Value Result budget) (cache : Cache Key Value) :
    (completion mu cache).map (runFunction fails tree cache) =
      run (fun _ => mu) fails tree cache := by
  have h := congrArg (fun law : FiniteRealLaw (Outcome Key Value Result × (Key → Value)) =>
    law.map Prod.fst) (eager_lazy_joint mu fails tree cache)
  apply eq_of_expect_eq
  intro test
  have he := congrArg (fun law : FiniteRealLaw (Outcome Key Value Result) => law.expect test) h
  simpa only [expect_map, expect_joint, expect_const] using he

/-- The target and guess may depend on the complete adaptive output. The
freshness guard is an event, not conditioning on previous unsuccessful guesses.
Its exact multiplicative probability is retained, including zero-mass cases. -/
theorem adaptive_fresh_guess [Nonempty Value]
    (fails : Key → Value → Bool) {budget : Nat}
    (tree : Tree Key Value Result budget) (cache : Cache Key Value)
    (target : Outcome Key Value Result → Key) (guess : Outcome Key Value Result → Value) :
    ((completion (uniform Value) cache).map
      (fun full => (runFunction fails tree cache full,full))).prob
        (fun pair => pair.1.2.1 (target pair.1) = none ∧
          pair.2 (target pair.1) = guess pair.1) =
      (run (fun _ => uniform Value) fails tree cache).prob
        (fun out => out.2.1 (target out) = none) / (Fintype.card Value : ℝ) := by
  rw [eager_lazy_joint, prob_joint]
  have hp : ∀ out : Outcome Key Value Result,
      (completion (uniform Value) out.2.1).prob
        (fun full => out.2.1 (target out) = none ∧ full (target out) = guess out) =
      indicator (fun o : Outcome Key Value Result => o.2.1 (target o) = none) out /
        (Fintype.card Value : ℝ) := by
    intro out
    by_cases hfresh : out.2.1 (target out) = none
    · have hm := fresh_marginal (uniform Value) out.2.1 (target out) hfresh
      have h := congrArg (fun law : FiniteRealLaw Value => law.prob (fun v => v = guess out)) hm
      rw [prob_map, prob_singleton_weight] at h
      simpa [hfresh, indicator, uniform, one_div] using h
    · simp [hfresh, prob, indicator, expect]
  simp_rw [hp]
  simp only [div_eq_mul_inv, expect_mul_const, prob]

end NuSeal.NativeCCA.ResidualOracle
