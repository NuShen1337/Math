import Paper.Bounds.JointBudgets.ChooseStage
import Paper.Bounds.JointBudgets.RisingBounds

/-! # A single decreasing window with alternating exact and moving readings -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

theorem interleaved_caps (E : V → V → Prop) :
    ∃ (D b : ℕ → ℕ) (u : ℕ → ℝ), StrictMono D ∧ StrictMono b ∧ StrictAnti u ∧
      Tendsto u atTop (𝓝[>] 0) ∧
      (∀ j, 0 < j → ∃ m,
        Reaches .complex E (u (2*j)/2) (soft .complex E - 1/(j:ℝ)) m ∧
        2*m ≤ D (2*j) ∧ allowance (Fintype.card V) (2*m) (u (2*j)/2) ≤ b (2*j)) ∧
      ∀ j, 0 < u (2*j+1) ∧ (b (2*j+1):ℝ)*u (2*j+1) < 1 := by
  choose d k v h using choose_stage E
  let S : ℕ → ℕ × ℕ × Set.Ioi (0:ℝ) := Nat.rec (0,0,⟨1,show (0:ℝ) < 1 from zero_lt_one⟩) fun n p =>
    (d n p.1 p.2.1 p.2.2,k n p.1 p.2.1 p.2.2,v n p.1 p.2.1 p.2.2)
  let D := fun n => (S n).1
  let b := fun n => (S n).2.1
  let u := fun n => (S n).2.2.val
  have hs (n : ℕ) := h n (D n) (b n) (S n).2.2
  have hu (n : ℕ) : 0 < u n := (S n).2.2.property
  refine ⟨D,b,u,strictMono_nat_of_lt_succ (fun n => (hs n).1),
    strictMono_nat_of_lt_succ (fun n => (hs n).2.1),
    strictAnti_nat_of_succ_lt (fun n => (hs n).2.2.1),decay hu ?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.cast_succ]
    exact (hs n).2.2.2.1
  · intro j hj
    have h' := (hs (2*j-1)).2.2.2.2.1 j (by omega)
    change (∃ m, Reaches .complex E (u (2*j-1+1)/2) _ m ∧
      2*m ≤ D (2*j-1+1) ∧ allowance (Fintype.card V) (2*m) (u (2*j-1+1)/2) ≤ b (2*j-1+1)) at h'
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*j)] at h'
    exact h'
  · intro j
    exact ⟨hu (2*j+1),(hs (2*j)).2.2.2.2.2 j rfl⟩

end BoundaryDomains.Bounds.JointBudget
