import Theoretical.CCA2.Games.NativeCCAProbability

/-! Direct list-to-CPA reduction, without guessing a query position.

The collector receives the public key and challenge ciphertext only. The two
uniform messages are private to the reduction; the first is used in the final
membership test. These are explicit finite experiments, not a postulated
one-wayness inequality. Efficient realization of the collector, and its link
to the native CCA game, are separate obligations.
-/
namespace NuSeal.NativeCCA.ListCPA
open FiniteRealLaw

abbrev Queries (Seed : Type*) (q : Nat) := Fin q → Option Seed

def Contains {Seed : Type*} {q : Nat} (queries : Queries Seed q) (s : Seed) : Prop :=
  ∃ i, queries i = some s

variable {Seed PK Core : Type*} [Fintype Seed] [Nonempty Seed]
  [Fintype PK] [Fintype Core] {q : Nat}

omit [Fintype PK] [Fintype Core] in
theorem uniform_membership (queries : Queries Seed q) :
    (uniform Seed).prob (Contains queries) ≤ (q : ℝ) / Fintype.card Seed := by
  classical
  have hi : ∀ i, (uniform Seed).prob (fun s => queries i = some s) ≤
      1 / (Fintype.card Seed : ℝ) := by
    intro i
    cases he : queries i with
    | none =>
      have hz : (uniform Seed).prob (fun s : Seed => none = some s) = 0 := by
        simp [prob, indicator, expect]
      rw [hz]
      positivity
    | some value =>
      have hp : (fun s : Seed => some value = some s) = (fun s => s = value) := by
        funext s
        simp [eq_comm]
      rw [hp, prob_singleton_weight]
      simp [uniform, one_div]
  change (uniform Seed).prob (fun s => ∃ i, queries i = some s) ≤ _
  simpa only [Fintype.card_fin, div_eq_mul_inv, one_mul] using
    union_bound_constant (uniform Seed) (fun i s => queries i = some s)
      (1 / (Fintype.card Seed : ℝ)) hi

omit [Fintype PK] [Fintype Core] in
theorem independent_membership (mu : FiniteRealLaw (Queries Seed q)) :
    (uniform Seed).expect (fun s => mu.prob (fun queries => Contains queries s)) ≤
      (q : ℝ) / Fintype.card Seed := by
  unfold prob
  rw [expect_comm]
  apply expect_le_const
  intro queries
  exact uniform_membership queries

/-- The reduction samples two independent uniform messages, gives the
collector only the encrypted branch, then tests the whole list for message 0.
The collector can include all its own randomness and adaptive transcript. -/
noncomputable def experiment (keys : FiniteRealLaw PK)
    (enc : PK → Seed → FiniteRealLaw Core)
    (collect : PK → Core → FiniteRealLaw (Queries Seed q)) (branch : Bool) :
    FiniteRealLaw Bool := by
  classical
  exact keys.bind fun pk => (uniform Seed).bind fun s0 =>
    (uniform Seed).bind fun s1 => (enc pk (if branch then s1 else s0)).bind fun c =>
      (collect pk c).map fun queries => decide (Contains queries s0)

noncomputable def hitProbability (keys : FiniteRealLaw PK)
    (enc : PK → Seed → FiniteRealLaw Core)
    (collect : PK → Core → FiniteRealLaw (Queries Seed q)) : ℝ :=
  keys.expect fun pk => (uniform Seed).expect fun s =>
    (enc pk s).expect fun c => (collect pk c).prob (fun queries => Contains queries s)

theorem branch_probability (keys : FiniteRealLaw PK)
    (enc : PK → Seed → FiniteRealLaw Core)
    (collect : PK → Core → FiniteRealLaw (Queries Seed q)) (branch : Bool) :
    (experiment keys enc collect branch).prob (fun b => b = true) =
      keys.expect (fun pk => (uniform Seed).expect fun s0 =>
        (uniform Seed).expect fun s1 => (enc pk (if branch then s1 else s0)).expect
          fun c => (collect pk c).prob (fun queries => Contains queries s0)) := by
  classical
  simp only [experiment, prob, expect_bind, expect_map]
  congr 1
  funext pk
  congr 1
  funext s0
  congr 1
  funext s1
  congr 1
  funext c
  apply expect_congr
  intro queries
  simp [indicator]

theorem hit_branch (keys : FiniteRealLaw PK)
    (enc : PK → Seed → FiniteRealLaw Core)
    (collect : PK → Core → FiniteRealLaw (Queries Seed q)) :
    (experiment keys enc collect false).prob (fun b => b = true) =
      hitProbability keys enc collect := by
  rw [branch_probability]
  simp only [Bool.false_eq_true, ↓reduceIte, expect_const, hitProbability]

theorem independent_branch (keys : FiniteRealLaw PK)
    (enc : PK → Seed → FiniteRealLaw Core)
    (collect : PK → Core → FiniteRealLaw (Queries Seed q)) :
    (experiment keys enc collect true).prob (fun b => b = true) ≤
      (q : ℝ) / Fintype.card Seed := by
  rw [branch_probability]
  apply expect_le_const
  intro pk
  have h := independent_membership ((uniform Seed).bind fun s1 =>
    (enc pk s1).bind (collect pk))
  simpa only [prob, expect_bind, ↓reduceIte] using h

/-- Native IND normalization is half the absolute acceptance gap. There is
no multiplicative query-count loss: duplicates and padding are allowed. -/
theorem hit_le_cpa (keys : FiniteRealLaw PK)
    (enc : PK → Seed → FiniteRealLaw Core)
    (collect : PK → Core → FiniteRealLaw (Queries Seed q)) :
    hitProbability keys enc collect ≤
      2 * |((experiment keys enc collect true).prob (fun b => b = true) -
        (experiment keys enc collect false).prob (fun b => b = true)) / 2| +
      (q : ℝ) / Fintype.card Seed := by
  have hi := independent_branch keys enc collect
  have ha := le_abs_self ((experiment keys enc collect false).prob (fun b => b = true) -
    (experiment keys enc collect true).prob (fun b => b = true))
  rw [abs_sub_comm] at ha
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hit_branch] at ha
  rw [hit_branch]
  linarith

end NuSeal.NativeCCA.ListCPA
