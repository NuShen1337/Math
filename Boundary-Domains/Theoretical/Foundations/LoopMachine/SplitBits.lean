import Theoretical.Foundations.LoopMachine.ShiftBits

/-! # Copying a reversed word into two stacks -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {i j k : ℕ}

theorem shift_two (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (s : Store) (b : Bool) (w : Bits) :
    Runs (shiftTwo i j k) (put s i (b::w))
      (put (put (put s j (b :: s j)) k (b :: s k)) i w) 5 := by
  have h₁ := Runs.read (put s i (b::w)) i j
  rw [put_here,put_there ij.symm,put_swap ij] at h₁
  have h₂ := shift_one ik (put s j (b :: s j)) b w false
  rw [put_there jk.symm] at h₂
  exact .seq h₁ h₂

theorem split_bits (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s : Store) (w : Bits) :
    Runs (.loop i (shiftTwo i j k)) (put s i w)
      (put (put (put s j (w.reverse ++ s j)) k (w.reverse ++ s k)) i []) (6*w.length+1) := by
  induction w generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    rw [put_back (s := s) (i := j) rfl,put_back (s := s) (i := k) rfl]
    exact .done (put_here _ _ _)
  | cons b w ih =>
    have ht := ih (put (put s j (b :: s j)) k (b :: s k))
    rw [put_there jk,put_here,put_here,put_swap jk.symm,put_twice,put_swap jk,put_twice] at ht
    rw [List.length_cons,show 6*(w.length+1)+1 = 1+5+(6*w.length+1) from by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [put_swap jk.symm] at ht
    exact .next (by simp [put_here]) (shift_two ij ik jk _ _ _) ht

theorem Can.split_bits {A : Type} {m : A → ℕ} {s : A → Store}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hu : Small m (fun x => (s x i).length)) :
    Can m s (fun x => put (put (put (s x) j ((s x i).reverse ++ s x j))
      k ((s x i).reverse ++ s x k)) i []) := by
  apply Can.exact_time (.loop i (shiftTwo i j k)) (((Small.const 6).mul hu).add (Small.const 1))
  intro x
  have hr := Stack.split_bits ij ik jk (s x) (s x i)
  rwa [put_back (s := s x) (i := i) rfl] at hr

end BoundaryDomains.Bounded.Stack
