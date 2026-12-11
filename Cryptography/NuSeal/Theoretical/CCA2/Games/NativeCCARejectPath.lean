import Theoretical.CCA2.Games.NativeCCAResidualOracle

/-! Adaptive hidden-value guesses along an all-reject execution.

Probes record a private bad-event flag but never return its value to the
continuation. The same full function is used for all repeated guesses. Public
queries may be interleaved arbitrarily, and their replies determine later
keys, guesses and control flow. Only guesses at not-yet-public rows count.
-/
namespace NuSeal.NativeCCA.RejectPath
open FiniteRealLaw LazyOracle ResidualOracle

universe u v w
inductive Tree (Key : Type u) (Value : Type v) (Result : Type w) : Nat → Nat → Type (max u v w) where
  | done {q d : Nat} (result : Result) : Tree Key Value Result q d
  | query {q d : Nat} (key : Key) (next : Value → Tree Key Value Result q d) :
      Tree Key Value Result (q+1) d
  | probe {q d : Nat} (key : Key) (guess : Value) (next : Tree Key Value Result q d) :
      Tree Key Value Result q (d+1)

variable {Key Value Result : Type*} [Fintype Key] [DecidableEq Key]
  [Fintype Value] [DecidableEq Value] [Fintype Result]

def erase {q d : Nat} (tree : Tree Key Value Result q d) : LazyOracle.Tree Key Value Result q :=
  match tree with
  | .done result => .done result
  | .query key next => .query key (fun value => erase (next value))
  | .probe _ _ next => erase next

def execute {q d : Nat} (tree : Tree Key Value Result q d)
    (cache : Cache Key Value) (full : Key → Value) : Outcome Key Value Result :=
  match tree with
  | .done result => (result,cache,false)
  | .query key next =>
    match cache key with
    | some value => execute (next value) cache full
    | none => execute (next (full key)) (Function.update cache key (some (full key))) full
  | .probe key guess next =>
    match cache key with
    | some _ => execute next cache full
    | none => mark (decide (full key = guess)) (execute next cache full)

omit [Fintype Key] [Fintype Value] [Fintype Result] in
theorem public_output_ignores_probes {q d : Nat} (tree : Tree Key Value Result q d)
    (cache : Cache Key Value) (full : Key → Value) :
    ((execute tree cache full).1,(execute tree cache full).2.1) =
      ((runFunction (fun _ _ => false) (erase tree) cache full).1,
        (runFunction (fun _ _ => false) (erase tree) cache full).2.1) := by
  induction tree generalizing cache with
  | done result => rfl
  | query key next ih =>
    cases hc : cache key with
    | some value => simpa only [execute,erase,runFunction,hc] using ih value cache
    | none =>
      simpa only [execute,erase,runFunction,hc,mark] using
        ih (full key) (Function.update cache key (some (full key)))
  | probe key guess next ih =>
    cases hc : cache key <;> simpa only [execute,erase,hc,mark] using ih cache

theorem prob_or_le {Omega : Type*} [Fintype Omega]
    (mu : FiniteRealLaw Omega) (p r : Omega → Prop) :
    mu.prob (fun o => p o ∨ r o) ≤ mu.prob p + mu.prob r := by
  classical
  unfold prob
  rw [← expect_add]
  apply expect_mono
  intro o
  by_cases hp : p o <;> by_cases hr : r o <;> simp [indicator,hp,hr]

omit [Fintype Result] [DecidableEq Value] in
theorem fresh_guess_probability [Nonempty Value] (cache : Cache Key Value)
    (key : Key) (guess : Value) (hfresh : cache key = none) :
    (completion (uniform Value) cache).prob (fun full => full key = guess) =
      1 / (Fintype.card Value : ℝ) := by
  have h := congrArg (fun law : FiniteRealLaw Value => law.prob (fun value => value = guess))
    (fresh_marginal (uniform Value) cache key hfresh)
  rw [prob_map,prob_singleton_weight] at h
  simpa only [uniform,one_div] using h

omit [Fintype Result] in
/-- A linear bound in the number of probes, with no factor for public
queries and no resampling of repeated hidden guesses. This is a bound on
the actual fixed-function experiment, not on conditional transcript laws. -/
theorem adaptive_probe_bound [Nonempty Value] {q d : Nat}
    (tree : Tree Key Value Result q d) (cache : Cache Key Value) :
    (completion (uniform Value) cache).prob (fun full => (execute tree cache full).2.2 = true) ≤
      (d : ℝ) / (Fintype.card Value : ℝ) := by
  induction tree generalizing cache with
  | done result =>
    simp [execute,prob,indicator,expect]
    positivity
  | @query q d key next ih =>
    cases hc : cache key with
    | some value => simpa only [execute,hc] using ih value cache
    | none =>
      unfold prob indicator
      simp only [execute,hc]
      rw [reveal_one (uniform Value) cache key hc (fun value full =>
        if (execute (next value) (Function.update cache key (some value)) full).2.2 = true
          then 1 else 0)]
      apply expect_le_const
      intro value
      calc
        _ = (completion (uniform Value) (Function.update cache key (some value))).prob
            (fun full => (execute (next value) (Function.update cache key (some value)) full).2.2 = true) := by
          apply expect_congr
          intro full
          by_cases hf : (execute (next value) (Function.update cache key (some value)) full).2.2 = true
          · simp [FiniteRealLaw.indicator,hf]
          · simp [FiniteRealLaw.indicator,hf]
        _ ≤ _ := ih value (Function.update cache key (some value))
  | @probe q d key guess next ih =>
    have hd : (d : ℝ) / Fintype.card Value ≤ ((d+1:Nat):ℝ) / Fintype.card Value := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.le_succ d
    cases hc : cache key with
    | some value => simpa only [execute,hc] using (ih cache).trans hd
    | none =>
      have hu := prob_or_le (completion (uniform Value) cache)
        (fun full => full key = guess) (fun full => (execute next cache full).2.2 = true)
      have he : (fun full => (execute (.probe key guess next) cache full).2.2 = true) =
          (fun full => full key = guess ∨ (execute next cache full).2.2 = true) := by
        funext full
        simp [execute,hc,mark]
      rw [he]
      have hg := fresh_guess_probability cache key guess hc
      rw [hg] at hu
      have hi := ih cache
      calc
        _ ≤ 1 / (Fintype.card Value : ℝ) + (d : ℝ) / Fintype.card Value :=
          hu.trans (add_le_add le_rfl hi)
        _ = _ := by push_cast; ring

end NuSeal.NativeCCA.RejectPath
