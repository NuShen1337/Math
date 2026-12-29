import Theoretical.Foundations.Oracle.RatRules
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Finite sums and products with a computed bound -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u : A → ℕ}

theorem Run.nsum {f : A × ℕ → ℕ} (hf : Run X f) (hu : Run X u) :
    Run X (fun a => ∑ i ∈ Finset.range (u a), f (a,i)) := by
  refine hu.loop (T:=fun a n => ∑ i ∈ Finset.range n, f (a,i))
    (step:=fun z => z.2.2 + f (z.1,z.2.1)) ?_ ?_ ?_
  · exact (Run.const 0).ext (by simp)
  · exact Run.snd.right.nadd (hf.comp (Run.fst.pair Run.snd.left))
  · exact fun _ _ => Finset.sum_range_succ _ _

theorem Run.qsum {f : A × ℕ → ℚ} (hf : Run X f) (hu : Run X u) :
    Run X (fun a => ∑ i ∈ Finset.range (u a), f (a,i)) := by
  refine hu.loop (T:=fun a n => ∑ i ∈ Finset.range n, f (a,i))
    (step:=fun z => z.2.2 + f (z.1,z.2.1)) ?_ ?_ ?_
  · exact (Run.const 0).ext (by simp)
  · exact Run.snd.right.qadd (hf.comp (Run.fst.pair Run.snd.left))
  · exact fun _ _ => Finset.sum_range_succ _ _

theorem Run.nprod {f : A × ℕ → ℕ} (hf : Run X f) (hu : Run X u) :
    Run X (fun a => ∏ i ∈ Finset.range (u a), f (a,i)) := by
  refine hu.loop (T:=fun a n => ∏ i ∈ Finset.range n, f (a,i))
    (step:=fun z => z.2.2 * f (z.1,z.2.1)) ?_ ?_ ?_
  · exact (Run.const 1).ext (by simp)
  · exact Run.snd.right.nmul (hf.comp (Run.fst.pair Run.snd.left))
  · exact fun _ _ => Finset.prod_range_succ _ _

theorem Run.qprod {f : A × ℕ → ℚ} (hf : Run X f) (hu : Run X u) :
    Run X (fun a => ∏ i ∈ Finset.range (u a), f (a,i)) := by
  refine hu.loop (T:=fun a n => ∏ i ∈ Finset.range n, f (a,i))
    (step:=fun z => z.2.2 * f (z.1,z.2.1)) ?_ ?_ ?_
  · exact (Run.const 1).ext (by simp)
  · exact Run.snd.right.qmul (hf.comp (Run.fst.pair Run.snd.left))
  · exact fun _ _ => Finset.prod_range_succ _ _

end BoundaryDomains.Effective
