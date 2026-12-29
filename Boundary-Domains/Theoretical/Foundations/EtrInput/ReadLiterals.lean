import Theoretical.Foundations.EtrInput.SkipFields

/-! # Copying a variable-length bit field without making a unary numeral -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem slice_read (p s u : Bits) :
    slice (p ++ (u ++ s)) p.length u.length = u := by
  apply List.ext_getElem
  · simp [slice]
  intro i _ hi
  simp only [slice,List.getElem_ofFn]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
  rfl

theorem field_read (p s u : Bits) :
    wordAt (p ++ (fieldCode u ++ s)) p.length = u := by
  rw [wordAt,fieldCode,List.append_assoc (unitCode u.length),after_unary,read_head,
    ← List.append_assoc,slice_read]

theorem emit_slice (hx : Quick S x) (hn : Quick S n) :
    Emit S (fun a => slice (S a).word (x a) (n a)) := by
  exact Emit.bits hn (h := fun z => (S z.1).atBit (x z.1+z.2)) (hx.up.add Quick.index).input

theorem emit_word (hx : Quick S x) :
    Emit S (fun a => wordAt (S a).word (x a)) :=
  emit_slice (quick_unary hx) (read_unary hx)

end BoundaryDomains.EtrInput
