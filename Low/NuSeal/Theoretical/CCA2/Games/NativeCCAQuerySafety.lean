import Theoretical.CCA2.Sampling.NativeCCATwoStageLazy

/-! Correctness of every row actually used by an adaptive execution.
The predicate checks repeated reads as well as fresh reads. The probability
bound is charged only when a row is first sampled; an initially good cache
supplies correctness of hits. Unqueried rows are unrestricted.
-/
namespace NuSeal.NativeCCA.QuerySafety
open FiniteRealLaw LazyOracle ResidualOracle TwoStageLazy

variable {Key Value Result : Type*} [DecidableEq Key]

def Safe (fails : Key → Value → Bool) {q : Nat} (tree : Tree Key Value Result q)
    (cache : Cache Key Value) (full : Key → Value) : Prop :=
  match tree with
  | .done _ => True
  | .query key next => match cache key with
    | some value => fails key value = false ∧ Safe fails (next value) cache full
    | none => fails key (full key) = false ∧
        Safe fails (next (full key)) (Function.update cache key (some (full key))) full

theorem safe_of_fresh_flag_false (fails : Key → Value → Bool) {q : Nat}
    (tree : Tree Key Value Result q) (cache : Cache Key Value) (full : Key → Value)
    (good : GoodCache fails cache) (hflag : (runFunction fails tree cache full).2.2 = false) :
    Safe fails tree cache full := by
  induction tree generalizing cache with
  | done result => trivial
  | query key next ih =>
    cases hc : cache key with
    | some value =>
      simp only [Safe,hc]
      exact ⟨good key value hc,ih value cache good (by simpa only [runFunction,hc] using hflag)⟩
    | none =>
      simp only [Safe,hc]
      have hh : fails key (full key) = false ∧
          (runFunction fails (next (full key)) (Function.update cache key (some (full key))) full).2.2 = false := by
        simpa [runFunction,hc,mark] using hflag
      exact ⟨hh.1,ih (full key) (Function.update cache key (some (full key)))
        (update_good fails cache good key (full key) hh.1) hh.2⟩

theorem safe_cast {a b : Nat} (h : a = b) (fails : Key → Value → Bool)
    (tree : Tree Key Value Result a) (cache : Cache Key Value) (full : Key → Value) :
    Safe fails (castBudget h tree) cache full ↔ Safe fails tree cache full := by
  cases h
  rfl

theorem safe_padLeft {q : Nat} (extra : Nat) (fails : Key → Value → Bool)
    (tree : Tree Key Value Result q) (cache : Cache Key Value) (full : Key → Value) :
    Safe fails (padLeft extra tree) cache full ↔ Safe fails tree cache full := by
  induction tree generalizing cache with
  | done result => rfl
  | query key next ih =>
    simp only [padLeft,safe_cast,Safe]
    cases hc : cache key <;> simp only [ih]

/-- A probability bound for the actual full-function execution, derived
from the checked lazy sampler and its fresh-failure flag. -/
theorem unsafe_probability_le [Fintype Key] [Fintype Value] [Fintype Result]
    (mu : FiniteRealLaw Value) (fails : Key → Value → Bool)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ key, mu.prob (fun value => fails key value = true) ≤ delta)
    {q : Nat} (tree : Tree Key Value Result q) (cache : Cache Key Value)
    (good : GoodCache fails cache) :
    (completion mu cache).prob (fun full => ¬ Safe fails tree cache full) ≤ (q : ℝ)*delta := by
  have hf := failure_probability_le (fun _ => mu) fails delta hdelta hone tree cache
  rw [← eager_lazy_output mu fails tree cache,prob_map] at hf
  apply le_trans (b := (completion mu cache).prob (fun full => (runFunction fails tree cache full).2.2 = true))
  · apply prob_mono
    intro full hbad
    cases hb : (runFunction fails tree cache full).2.2 with
    | false => exact (hbad (safe_of_fresh_flag_false fails tree cache full good hb)).elim
    | true => rfl
  · exact hf

end NuSeal.NativeCCA.QuerySafety
