import Statement.Foundations.EtrInput.BinaryClauses
import Theoretical.Foundations.EtrInput.TokenLengths
import Theoretical.Foundations.EtrInput.ReadLiterals
import Theoretical.Foundations.EtrInput.LocateRecords

/-! # The three name positions and row boundary in the ETR-INV word -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem row_tag_length (u : Bits) (r : Row) : u.length+2 = (u ++ tag r).length := by
  cases r <;> simp [tag]

theorem end_clause (u : Bits) (r : Row) (v : Bits) :
    endRow (u ++ (rowWord r ++ v)) u.length = (u ++ rowWord r).length := by
  have he := advance_list after_field (u ++ tag r) v [field r 0,field r 1,field r 2]
  rw [endRow,row_tag_length u r]
  simpa only [rowWord,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_nil,List.append_assoc] using he

theorem field_three (u v a b c : Bits) :
    let w := u ++ (fieldCode a ++ (fieldCode b ++ (fieldCode c ++ v)))
    wordAt w u.length = a ∧ wordAt w (afterField w u.length) = b ∧
      wordAt w (afterField w (afterField w u.length)) = c := by
  dsimp only
  refine ⟨field_read _ _ _,?_⟩
  rw [after_field,← List.append_assoc,after_field,← List.append_assoc]
  refine ⟨?_,field_read _ _ _⟩
  rw [List.append_assoc (u ++ fieldCode a),field_read]

theorem name_in_row (u v : Bits) (r : Row) (j : ℕ) :
    let w := u ++ (rowWord r ++ v)
    wordAt w (beginField w u.length j) = field r (j%3) := by
  dsimp only [beginField]
  have he := field_three (u ++ tag r) v (field r 0) (field r 1) (field r 2)
  dsimp only at he
  rw [row_tag_length u r]
  have hj : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  rcases hj with h|h|h
  · rw [h]
    simpa only [rowWord,List.append_assoc,Function.iterate_succ_apply,Function.iterate_zero_apply] using he.1
  · rw [h]
    simpa only [rowWord,List.append_assoc,Function.iterate_succ_apply,Function.iterate_zero_apply] using he.2.1
  · rw [h]
    simpa only [rowWord,List.append_assoc,Function.iterate_succ_apply,Function.iterate_zero_apply] using he.2.2

theorem slot_read (p : Rows) (j : ℕ) (h : j / 3 < p.length) :
    wordAt (write p) (beginField (write p) (beginRow p (j/3)) j) = slot p j := by
  rw [slot,dite_eq_left h,write,present_record (f := rowWord) _ _ h,beginRow,start,
    name_in_row]

end BoundaryDomains.EtrInput
