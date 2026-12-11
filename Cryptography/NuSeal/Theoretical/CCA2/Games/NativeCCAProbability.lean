import Theoretical.CCA2.Games.NativeCCASyntax
import Theoretical.Primitives.PrimitiveLawRefinement

/-! Finite probability facts used by the classical-ROM CCA argument.
These theorems make no independence assertion about experiments sharing a key.
The coupling and query-event hypotheses are explicit; this file alone is not
a formal proof that the native oracle machine realizes those couplings.
-/
namespace NuSeal.NativeCCA
open FiniteRealLaw
open scoped BigOperators

theorem union_bound_constant {Omega I : Type*} [Fintype Omega] [Fintype I]
    (mu : FiniteRealLaw Omega) (events : I → Omega → Prop) (delta : ℝ)
    (h : ∀ i, mu.prob (events i) ≤ delta) :
    mu.prob (fun w => ∃ i, events i w) ≤ Fintype.card I * delta := by
  calc
    _ ≤ ∑ i, mu.prob (events i) := mu.prob_exists_le_sum events
    _ ≤ ∑ _ : I, delta := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- A word decoder fails only if at least one actual bit decoder fails. -/
theorem word_failure_bound {Omega Tape Core : Type*} [Fintype Omega] {n : Nat}
    (mu : FiniteRealLaw Omega) (enc : Bool → Tape → Core)
    (dec : Core → Option Bool) (s : Word n) (tapes : Omega → Fin n → Tape)
    (delta : ℝ)
    (h : ∀ i, mu.prob (fun w => dec (enc (s i) (tapes w i)) ≠ some (s i)) ≤ delta) :
    mu.prob (fun w => decodeWord dec (encryptWord enc s (tapes w)) ≠ some s) ≤ n * delta := by
  calc
    _ ≤ mu.prob (fun w => ∃ i, dec (enc (s i) (tapes w i)) ≠ some (s i)) :=
      mu.prob_mono fun w hw => decodeWord_failure_has_coordinate enc dec s (tapes w) hw
    _ ≤ _ := by simpa using union_bound_constant mu _ delta h

/-- The full random-function table is used only in this mathematical union
bound. The reduction never enumerates its exponentially many entries. -/
theorem all_seed_failure_bound {Omega : Type*} [Fintype Omega] {n : Nat}
    (mu : FiniteRealLaw Omega) (fails : Word n → Omega → Prop) (delta : ℝ)
    (h : ∀ s, mu.prob (fails s) ≤ n * delta) :
    mu.prob (fun w => ∃ s, fails s w) ≤ (2 : ℝ)^n * n * delta := by
  have hh := union_bound_constant mu fails ((n : ℝ) * delta) h
  simpa [Word, Fintype.card_fun, mul_assoc] using hh

/-- Fundamental identical-until-bad inequality on a concrete joint law. -/
theorem coupled_acceptance_gap {Omega : Type*} [Fintype Omega]
    (mu : FiniteRealLaw Omega) (left right : Omega → Bool) (bad : Omega → Prop)
    (hagrees : ∀ w, ¬ bad w → left w = right w) :
    |mu.prob (fun w => left w = true) - mu.prob (fun w => right w = true)| ≤
      mu.prob bad := by
  classical
  have hp : ∀ w, |indicator (fun w => left w = true) w -
      indicator (fun w => right w = true) w| ≤ indicator bad w := by
    intro w
    by_cases hb : bad w
    · cases hl : left w <;> cases hr : right w <;> simp [indicator, hb, hl, hr]
    · have he := hagrees w hb
      cases hl : left w <;> cases hr : right w <;> simp_all [indicator]
  calc
    _ = |∑ w, mu.weight w * (indicator (fun w => left w = true) w -
        indicator (fun w => right w = true) w)| := by
          simp [prob, expect, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ w, |mu.weight w * (indicator (fun w => left w = true) w -
        indicator (fun w => right w = true) w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ mu.prob bad := by
      unfold prob expect
      apply Finset.sum_le_sum
      intro w _
      rw [abs_mul, abs_of_nonneg (mu.nonneg w)]
      exact mul_le_mul_of_nonneg_left (hp w) (mu.nonneg w)

/-- The factor one half matches the native paper's IND normalization. -/
theorem two_branch_coupling_bound (p0 p1 common error : ℝ)
    (h0 : |p0 - common| ≤ error) (h1 : |p1 - common| ≤ error) :
    |(p1-p0)/2| ≤ error := by
  have ht := abs_sub_le p1 common p0
  rw [abs_sub_comm common p0] at ht
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Guessing an index in a query list, with padding, incurs exactly its
declared length as a loss. The list need not contain distinct seeds. -/
theorem list_hit_bound {Omega Seed : Type*} [Fintype Omega] {q : Nat}
    (mu : FiniteRealLaw Omega) (target : Omega → Seed)
    (queries : Omega → Fin q → Option Seed) :
    mu.prob (fun w => ∃ j, queries w j = some (target w)) ≤
      ∑ j, mu.prob (fun w => queries w j = some (target w)) :=
  mu.prob_exists_le_sum _

/-- Exact guessing probability for an unexposed uniform tag, independent of
the all-reject simulation transcript. No conditioning on failed guesses. -/
theorem fresh_tag_guess {Omega Tag : Type*} [Fintype Omega] [Fintype Tag] [Nonempty Tag]
    (mu : FiniteRealLaw Omega) (guess : Omega → Tag) :
    (mu.joint (fun _ => uniform Tag)).prob (fun w => w.2 = guess w.1) =
      1 / (Fintype.card Tag : ℝ) := by
  rw [prob_joint]
  have he : ∀ w, (uniform Tag).prob (fun t => t = guess w) =
      1 / (Fintype.card Tag : ℝ) := by
    intro w
    rw [prob_singleton_weight]
    simp [uniform, one_div]
  simp_rw [he]
  exact expect_const _ _

theorem repeated_fresh_tag_guesses {Omega Tag : Type*} [Fintype Omega] [Fintype Tag]
    [Nonempty Tag] {d : Nat} (mu : FiniteRealLaw Omega) (guess : Fin d → Omega → Tag) :
    (mu.joint (fun _ => uniform Tag)).prob (fun w => ∃ i, w.2 = guess i w.1) ≤
      (d : ℝ) / Fintype.card Tag := by
  have h := union_bound_constant (mu.joint (fun _ => uniform Tag))
    (fun i w => w.2 = guess i w.1) (1 / (Fintype.card Tag : ℝ))
    (fun i => le_of_eq (fresh_tag_guess mu (guess i)))
  simpa [div_eq_mul_inv] using h

theorem parameter_seed_bounds (N : Nat) (hN : 16 ≤ N) :
    1 ≤ N/4 ∧ N/4 ≤ N ∧ 3*(N/4) ≤ N-N/4 := by omega

end NuSeal.NativeCCA
