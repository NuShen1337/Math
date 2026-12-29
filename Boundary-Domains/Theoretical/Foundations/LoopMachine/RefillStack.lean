import Theoretical.Foundations.LoopMachine.ShiftBits

/-! # Moving a word to a vacant register without reversing its bits -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {m : A → ℕ} {s : A → Store} {i j k : ℕ}

theorem Can.reverse (ij : i ≠ j) (hj : ∀ x, s x j = [])
    (hu : Small m (fun x => (s x i).length)) :
    Can m s (fun x => put (put (s x) i []) j (s x i).reverse) := by
  apply (Can.shift ij false hu).finish
  intro x
  rw [hj, List.append_nil, put_swap ij.symm]
  rfl

theorem Can.refill (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hj : ∀ x, s x j = []) (hk : ∀ x, s x k = [])
    (hu : Small m (fun x => (s x i).length)) :
    Can m s (fun x => put (put (s x) i []) j (s x i)) := by
  let t := fun x => put (put (s x) i []) k (s x i).reverse
  have ht : ∀ x, t x j = [] := by
    intro x
    simp only [t,put_there jk,put_there ij.symm,hj]
  have hb : Small m (fun x => (t x k).length) := by
    simpa only [t,put_here,List.length_reverse] using hu
  apply (Can.reverse ik hk hu).thenDo
  apply (Can.reverse jk.symm ht hb).finish
  intro x
  simp only [t,put_here,List.reverse_reverse,put_twice]
  rw [put_back (s := put (s x) i []) (i := k) ((put_there ik.symm _ _).trans (hk x))]

end BoundaryDomains.Bounded.Stack
