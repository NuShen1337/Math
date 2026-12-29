import Theoretical.Foundations.EtrInput.ScanClause
import Theoretical.Foundations.EtrInput.LocateRecords
import Theoretical.Foundations.EtrInput.ClauseWords

/-! # Extracting each variable name by a bounded scan -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

variable {p : A → Rows}

theorem read_count : Quick (base write) List.length := by
  apply (read_unary (Quick.const 0)).ext
  intro r
  exact read_head [] _ _

theorem row_position (hp : Pull (base write) S p) (hi : Quick S i) :
    Quick S (fun a => beginRow (p a) (i a)) := by
  have hh : Quick S (fun a => (unitCode (p a).length).length) :=
    (read_count.comp hp).succ.ext (fun _ => (unit_length _).symm)
  exact locate (h := fun a => unitCode (p a).length) (s := p)
    (fun a => (hp.1 a).symm) positive_row end_clause hh hi
    (quick_fields (Quick.index.add (.const 2)) 3)

theorem quick_begin (hi : Quick S i) (hj : Quick S j) :
    Quick S (fun a => beginField (S a).word (i a) (j a)) := by
  have h := hi.add (.const 2)
  have t := hj.mod (.const 3)
  apply ((t.eq (.const 0)).ite h
    ((t.eq (.const 1)).ite (quick_field h) (quick_field (quick_field h)))).ext
  intro a
  unfold beginField
  have ht : j a % 3 = 0 ∨ j a % 3 = 1 ∨ j a % 3 = 2 := by omega
  rcases ht with e|e|e <;> simp [e]

theorem read_slot (hp : Pull (base write) S p) (hj : Quick S j) :
    Emit S (fun a => slot (p a) (j a)) := by
  have hi := hj.div (.const 3)
  have ht := hi.lt (read_count.comp hp)
  have hf := quick_begin (row_position hp hi) hj
  apply (Emit.ite ht (emit_word hf) (Emit.literal [])).ext
  intro a
  have hw : (S a).word = write (p a) := (hp.1 a).symm
  rw [hw]
  by_cases e : j a / 3 < (p a).length
  · rw [ite_eq_left e,slot_read _ _ e]
  · rw [ite_eq_right e,slot,dite_eq_right e]

end BoundaryDomains.EtrInput
