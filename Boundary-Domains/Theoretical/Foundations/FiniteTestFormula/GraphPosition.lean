import Statement.Foundations.FiniteTestFormula.NumberReader
import Theoretical.Foundations.FiniteDecision.GraphCode

/-! # Reading a bit in row-major order -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem row_major {u v : ℕ} (p : Fin u → Fin v → Bool) (i : Fin u) (j : Fin v) :
    (List.ofFn (fun r => List.ofFn (p r))).flatten[v*i.val+j.val]? = some (p i j) := by
  induction u with
  | zero => exact Fin.elim0 i
  | succ u ih =>
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [List.ofFn_succ,List.flatten_cons,Fin.val_zero,mul_zero,zero_add,
        List.getElem?_append_left (by simp),List.getElem?_ofFn,
        dite_eq_left j.isLt]
    · rw [List.ofFn_succ,List.flatten_cons,Fin.val_succ,Nat.mul_succ,
        List.getElem?_append_right (by rw [List.length_ofFn];omega),List.length_ofFn,
        show v*r.val+v+j.val-v = v*r.val+j.val by omega]
      exact ih (fun s => p s.succ) r

theorem graph_at (T : Graph) (i j : Fin T.n) :
    (graphCode T)[T.n+1+(T.n*i.val+j.val)]? = some (decide (T.G.Adj i j)) := by
  rw [graphCode,List.getElem?_append_right (by rw [unit_length];omega),
    unit_length,Nat.add_sub_cancel_left]
  exact row_major (fun i j => decide (T.G.Adj i j)) i j

end BoundaryDomains.Bounded
