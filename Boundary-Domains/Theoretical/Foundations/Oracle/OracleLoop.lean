import Theoretical.Foundations.Oracle.AtomLogic
import Theoretical.Foundations.Oracle.CountedSteps
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Order.Lattice.Nat

/-! # Bounded tests, powers and maxima -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : A → ℕ} {r : A × ℕ → Prop}

theorem Run.npow (hu : Run X u) (hv : Run X v) :
    Run X (fun a => u a ^ v a) := by
  refine hv.loop (T:=fun a n => u a ^ n)
    (step:=fun z => z.2.2 * u z.1) ?_ ?_ (fun a n => pow_succ _ _)
  · exact (Run.const 1).ext (by simp)
  · exact Run.snd.right.nmul (hu.comp Run.fst)

theorem Run.sup {f : A × ℕ → ℕ} (hf : Run X f) (hu : Run X u) :
    Run X (fun a => (Finset.range (u a)).sup fun i => f (a,i)) := by
  refine hu.loop (T:=fun a n => (Finset.range n).sup fun i => f (a,i))
    (step:=fun z => max (f (z.1,z.2.1)) z.2.2) ?_ ?_ ?_
  · exact (Run.const 0).ext (by simp)
  · exact (hf.comp (Run.fst.pair Run.snd.left)).nmax Run.snd.right
  · intro a n
    rw [Finset.range_add_one,Finset.sup_insert]

theorem Computes.ex_lt (hr : Computes X r) (hu : Run X u) :
    Computes X (fun a => ∃ i < u a, r (a,i)) := by
  refine hu.loop (T:=fun a n => flag (fun m => ∃ i < m, r (a,i)) n)
    (step:=fun z => if r (z.1,z.2.1) then 0 else z.2.2) ?_ ?_ ?_
  · exact (Run.const 1).ext (by simp [flag])
  · exact (hr.comp (Run.fst.pair Run.snd.left)).ite (.const 0) Run.snd.right
  · intro a n
    by_cases h : r (a,n) <;> simp [flag,Nat.exists_lt_succ_right,h]

theorem Computes.all_lt (hr : Computes X r) (hu : Run X u) :
    Computes X (fun a => ∀ i < u a, r (a,i)) := by
  exact (hr.not.ex_lt hu).not.ext (fun a => by simp)

theorem Computes.ex_le (hr : Computes X r) (hu : Run X u) :
    Computes X (fun a => ∃ i ≤ u a, r (a,i)) := by
  exact (hr.ex_lt hu.succ).ext (fun a => by simp only [Nat.lt_succ_iff])

theorem Computes.all_le (hr : Computes X r) (hu : Run X u) :
    Computes X (fun a => ∀ i ≤ u a, r (a,i)) := by
  exact (hr.all_lt hu.succ).ext (fun a => by simp only [Nat.lt_succ_iff])

end BoundaryDomains.Effective
