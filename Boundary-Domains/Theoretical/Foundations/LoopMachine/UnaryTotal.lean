import Theoretical.Foundations.LoopMachine.UnaryOrder

/-! # A bounded sum of independently evaluated terms -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {f g u v l : A → ℕ}

theorem NumberProgram.total (hf : NumberProgram B f) (w : A → ℕ → ℕ)
    (hl : Small B.mass l) (hb : ∀ x i, i < f x → w x i ≤ l x)
    (term : ∀ {D : Type} (P : Frame D) (π : D → A) (j : D → ℕ),
      (∀ y, j y < f (π y)) → Access B P π → NumberProgram P j →
      NumberProgram P (fun y => w (π y) (j y))) :
    NumberProgram B (fun x => ∑ i ∈ Finset.range (f x), w x i) := by
  apply hf.counted (fun x k => ∑ i ∈ Finset.range k, w x i) _ (hf.small.mul hl)
  · intro x k hk
    have he := Finset.sum_le_sum
      (s := Finset.range k) (fun i hi => hb x i ((Finset.mem_range.mp hi).trans_le hk))
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at he
    exact he.trans (Nat.mul_le_mul_right _ hk)
  · intro D P π j hj hπ hi hu
    apply (hu.add (term P π j hj hπ hi)).ext
    intro y
    rw [Finset.sum_range_succ]
  · exact (NumberProgram.const B 0).ext (fun _ => by simp)

end BoundaryDomains.Bounded.Stack
