import Theoretical.Hierarchy.Advice.PrefixRetryModel
import Theoretical.Hierarchy.Advice.PrefixTester
import Mathlib.Tactic.Linarith

namespace NPOracle.PrefixSearch

variable {Ω : Type} (run : Ω → Option Bool)

theorem retry_none (k : Nat) (t : Fin k → Ω) :
    retry run k t = none ↔ ∀ i, run (t i) = none := by
  induction k with
  | zero => simp [retry]
  | succ k ih =>
    rw [retry,Fin.forall_fin_succ]
    cases e : run (t 0) with
    | none =>
      simp only [true_and]
      exact ih (Fin.tail t)
    | some b => simp

theorem retry_safe (b : Bool) (h : ∀ t, run t = none ∨ run t = some b)
    (k : Nat) (t : Fin k → Ω) :
    retry run k t = none ∨ retry run k t = some b := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [retry]
    rcases h (t 0) with e | e
    · rw [e]
      exact ih (Fin.tail t)
    · rw [e]
      exact Or.inr rfl

variable [Fintype Ω]

theorem failure_count (k : Nat) :
    eventCount (Fin k → Ω) (fun t => retry run k t = none) =
      eventCount Ω (fun t => run t = none) ^ k := by
  simp only [retry_none]
  let e := Equiv.subtypePiEquivPi (β := fun _ : Fin k => Ω) (p := fun _ t => run t = none)
  rw [eventCount_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin, ← eventCount_card]

theorem failure_probability (k : Nat) :
    unfinished run k = ((eventCount Ω (fun t => run t = none) : ℝ) / Fintype.card Ω) ^ k := by
  unfold unfinished
  rw [failure_count,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,div_pow]

theorem expected_attempts [Nonempty Ω]
    (h : 3 * eventCount Ω (fun t => run t = none) ≤ Fintype.card Ω) :
    ExpectedAtMost run (3 / 2) := by
  let p : ℝ := eventCount Ω (fun t => run t = none) / (Fintype.card Ω : ℝ)
  have pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have lo : 0 ≤ p := by unfold p; positivity
  have hi : p ≤ 1 / 3 := by
    apply (div_le_iff₀ pos).mpr
    have H : 3 * (eventCount Ω (fun t => run t = none) : ℝ) ≤ Fintype.card Ω := by
      exact_mod_cast h
    linarith
  have eq : unfinished run = fun k => p ^ k := funext (failure_probability run)
  refine ⟨(1-p)⁻¹,eq.symm ▸ hasSum_geometric_of_lt_one lo (by linarith),?_⟩
  rw [inv_eq_one_div]
  exact (div_le_iff₀ (by linarith : 0 < 1-p)).mpr (by linarith)

/-- A zero-error computation whose survival probabilities have sum at
most t is unfinished by time 3t with probability at most one third. -/
theorem cutoff (s : Nat → ℝ) (nonneg : ∀ n, 0 ≤ s n) (decreasing : Antitone s)
    {c : ℝ} (total : HasSum s c) (t : Nat) (bound : c ≤ t) :
    3 * s (3*t) ≤ 1 := by
  let N := 3*t
  have step : (N + 1 : ℕ) * s N ≤ c := by
    calc
      _ = ∑ _i ∈ Finset.range (N+1), s N := by simp
      _ ≤ ∑ i ∈ Finset.range (N+1), s i :=
        Finset.sum_le_sum fun _ hi => decreasing (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ ≤ ∑' i, s i := total.summable.sum_le_tsum _ (fun i _ => nonneg i)
      _ = c := total.tsum_eq
  have h := step.trans bound
  have pos : (0 : ℝ) < 3 * t + 1 := by positivity
  apply le_of_mul_le_mul_left _ pos
  simp only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
  linarith

namespace Tester

open BitOracleTime TodaExistential.Timed

theorem restart (P : Tester) (R : Task) {L : List Bool → Prop} (h : P.Reliable R L)
    (w : List Bool) :
    ExpectedAtMost (P.attempt R w) (3/2) ∧
    ∀ k t, retry (P.attempt R w) k t = none ∨
      retry (P.attempt R w) k t = some (characteristic L w) :=
  ⟨expected_attempts _ (h w).2,retry_safe _ _ (h w).1⟩

end Tester

end NPOracle.PrefixSearch
