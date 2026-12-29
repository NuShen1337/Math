import Statement.Foundations.RealInput.BinaryDecision

/-! # Primitive recursive unary fields and variable identifiers -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem unary_field : Primrec unitCode := by
  have h := Primrec.list_map Primrec.list_range (g := fun _ _ => true) (Primrec.const _).to₂
  refine (Primrec.list_append.comp h (.const [false])).of_eq ?_
  intro n
  rw [List.map_const',List.length_range]
  rfl

theorem bit_field : Primrec fieldCode :=
  Primrec.list_append.comp (unary_field.comp Primrec.list_length) Primrec.id

theorem append_word {f g : A → Bits} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ++ g a) :=
  Primrec.list_append.comp hf hg

theorem append_const {f : A → Bits} (s : Bits) (hf : Primrec f) :
    Primrec (fun a => s ++ f a) :=
  append_word (.const s) hf

theorem at_left {f : A → ℕ} (hf : Primrec f) : Primrec (fun a => (f a).unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp hf)

theorem at_right {f : A → ℕ} (hf : Primrec f) : Primrec (fun a => (f a).unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp hf)

theorem pair_digits {X Y : Type} [Alphabet X] [Alphabet Y] [Primcodable X] [Primcodable Y]
    (hx : Primrec (read : ℕ → X)) (hy : Primrec (read : ℕ → Y)) :
    Primrec (read : ℕ → X × Y) :=
  (hx.comp (at_left .id)).pair (hy.comp (at_right .id))

theorem tuple_digits : Primrec keyCode := by
  have h₁ : Primrec (fun t : Key => t.2) := Primrec.snd
  have h₂ := Primrec.snd.comp h₁
  have h₃ := Primrec.snd.comp h₂
  have h₄ := Primrec.snd.comp h₃
  exact append_word (append_word (append_word (append_word
    (append_word (unary_field.comp Primrec.fst) (unary_field.comp (Primrec.fst.comp h₁)))
    (unary_field.comp (Primrec.fst.comp h₂))) (unary_field.comp (Primrec.fst.comp h₃)))
    (unary_field.comp (Primrec.fst.comp h₄))) (unary_field.comp (Primrec.snd.comp h₄))

theorem key_digits : Primrec (fun n : ℕ => keyCode (read n)) := by
  have h : Primrec (read : ℕ → ℕ) := Primrec.id
  exact tuple_digits.comp (pair_digits h
    (pair_digits h (pair_digits h (pair_digits h (pair_digits h h)))))

end BoundaryDomains.RealInput
