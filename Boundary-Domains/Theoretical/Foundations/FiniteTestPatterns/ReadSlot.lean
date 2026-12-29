import Statement.Foundations.FiniteTestPatterns.BoundedWord
import Theoretical.Foundations.FiniteTestFormula.GraphPosition

/-! # A direct row-major lookup on the instance tape -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

theorem BoundedList.size :
    p.tape.length = (p.count+1)+(p.vars+1)+p.count*p.width := by
  rw [tape,List.length_append,List.length_append,unit_length,unit_length,
    flattened_length p.line (m := p.width) (fun _ => List.length_ofFn)]

theorem BoundedList.at_cell (i : ℕ) {k : ℕ} (hk : k < p.width) :
    p.tape[p.address i k]? = some (p.cell (p.atRow i) k) := by
  rw [tape,address,List.getElem?_append_right (by
    rw [List.length_append,unit_length,unit_length]
    exact Nat.le_add_right _ _),List.length_append,unit_length,unit_length,Nat.add_sub_cancel_left]
  exact row_major (fun j (t : Fin p.width) => p.cell j t.val) (p.atRow i) ⟨k,hk⟩

theorem BoundedList.at_rule (i : ℕ) (t : Option I) :
    p.tape[p.address i ((Fintype.equivFin (Option I)) t).val]? = some true ↔
      p.kind (p.atRow i) = t := by
  have hk := ((Fintype.equivFin (Option I)) t).isLt
  rw [p.at_cell _ (hk.trans_le (Nat.le_add_right _ _))]
  simp only [cell,ite_eq_left hk,Option.some.injEq,decide_eq_true_eq,
    ← Fin.ext_iff,Equiv.apply_eq_iff_eq]

end BoundaryDomains.Bounded
