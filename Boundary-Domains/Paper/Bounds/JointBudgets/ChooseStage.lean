import Paper.Bounds.JointBudgets.SoftSchedule
import Paper.Bounds.JointBudgets.ExactSchedule

/-! # Raising both integer caps at each step of an interleaving -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

theorem choose_stage (E : V → V → Prop) (n M B : ℕ) (s : Set.Ioi (0:ℝ)) :
    ∃ (D b : ℕ) (z : Set.Ioi (0:ℝ)), M < D ∧ B < b ∧ z.val < s.val ∧
      z.val ≤ 1/((n:ℝ)+1) ∧
      (∀ j, n+1 = 2*j → ∃ m,
        Reaches .complex E (z.val/2) (soft .complex E - 1/(j:ℝ)) m ∧
        2*m ≤ D ∧ allowance (Fintype.card V) (2*m) (z.val/2) ≤ b) ∧
      (∀ j, n+1 = 2*j+1 → (b:ℝ)*z.val < 1) := by
  have hs : 0 < s.val := s.property
  let x := min (s.val/2) (1/((n:ℝ)+1))
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < s.val := (min_le_left _ _).trans_lt (half_lt_self hs)
  by_cases hn : ∃ j, n+1 = 2*j
  · obtain ⟨j,hj⟩ := hn
    have hp : 0 < j := by omega
    obtain ⟨m,hm⟩ := below_soft (E := E) (F := .complex) (half_pos hx)
      (sub_lt_self _ (show 0 < 1/(j:ℝ) by positivity))
    refine ⟨max (M+1) (2*m),max (B+1) (allowance (Fintype.card V) (2*m) (x/2)),
      ⟨x,hx⟩,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),hx',min_le_right _ _,?_,?_⟩
    · intro k hk
      have h : k = j := by omega
      subst k
      exact ⟨m,hm,le_max_right _ _,le_max_right _ _⟩
    · intro k hk
      omega
  · let y := min x (1/(((B+1:ℕ):ℝ)+1))
    have hy : 0 < y := by unfold y; positivity
    refine ⟨M+1,B+1,⟨y,hy⟩,Nat.lt_succ_self _,Nat.lt_succ_self _,
      (min_le_left _ _).trans_lt hx',(min_le_left _ _).trans (min_le_right _ _),
      fun j hj => (hn ⟨j,hj⟩).elim,?_⟩
    intro _ _
    have h : y * (((B+1:ℕ):ℝ)+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    change ((B+1:ℕ):ℝ)*y < 1
    nlinarith

end BoundaryDomains.Bounds.JointBudget
