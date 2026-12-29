import Theoretical.Foundations.EtrInput.SkipFields

/-! # Writing a bounded list of transformed records -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem flatten_prefix (f : V → Bits) (s : List V) (m : ℕ) :
    blocks m (fun j => if hj : j < s.length then f s[j] else []) = (s.take m).flatMap f := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [block_tail,ih]
    by_cases h : m < s.length
    · rw [dite_eq_left h,List.take_succ_eq_append_getElem h,List.flatMap_append,List.flatMap_singleton]
    · have hh := Nat.le_of_not_lt h
      rw [dite_eq_right h,List.append_nil,List.take_of_length_le hh,
        List.take_of_length_le (Nat.le_succ_of_le hh)]

theorem emit_records {f : V → Bits} {s : A → List V}
    (hn : Quick S n) (hl : ∀ a, (s a).length ≤ n a)
    (he : Emit (extend S)
      (fun z => if hj : z.2 < (s z.1).length then f (s z.1)[z.2] else [])) :
    Emit S (fun a => (s a).flatMap f) := by
  apply (Emit.blocks hn he).ext
  intro a
  exact (flatten_prefix f (s a) (n a)).trans (by rw [List.take_of_length_le (hl a)])

end BoundaryDomains.EtrInput
