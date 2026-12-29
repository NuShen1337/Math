import Statement.Foundations.RealInput.ParseWord
import Theoretical.Foundations.RealInput.NumberedFields

/-! # Primitive recursion on the already translated subexpressions -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem builder : Primrec₂ row := by
  have hn : Primrec (fun z : ℕ × List Bits => z.1) := Primrec.fst
  have hm := Primrec.nat_sub.comp hn (.const 1)
  have ht := at_left hm
  have hu := at_right hm
  have hs : Primrec (fun z : ℕ × List Bits => z.2) := Primrec.snd
  have hl := (Primrec.list_getD ([] : Bits)).comp hs (at_left hu)
  have hr := (Primrec.list_getD ([] : Bits)).comp hs (at_right hu)
  have hk := append_const [false,false] (bit_field.comp (key_digits.comp hu))
  have hq := append_const [false,true] (rational_digits.comp hu)
  have htag := Primrec.ite (Primrec.eq.comp ht (.const 2))
    (.const [true,false]) (.const [true,true])
  exact (Primrec.ite (Primrec.eq.comp hn (.const 0)) (.const (text (.rational 0)))
    (Primrec.ite (Primrec.eq.comp ht (.const 0)) hk
      (Primrec.ite (Primrec.eq.comp ht (.const 1)) hq
        (append_word (append_word htag hl) hr)))).to₂

theorem prior {x j : ℕ} (h : j < x) :
    ((List.range x).map translate).getD j [] = translate j := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range]
  · simp
  · exact h

theorem build_exact (n : ℕ) :
    row n ((List.range n).map translate) = translate n := by
  cases n with
  | zero => rw [translate,parse]; rfl
  | succ n =>
    have h₁ : n.unpair.2.unpair.1 < n+1 :=
      Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    have h₂ : n.unpair.2.unpair.2 < n+1 :=
      Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    rw [row,translate,parse]
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,prior h₁,prior h₂]
    split_ifs <;> rfl

theorem primitive_translation : Primrec translate := by
  have h : Primrec₂ (fun _ : ℕ => translate) := by
    refine Primrec.nat_strong_rec _ (g := fun _ t => some (row t.length t))
      (Primrec.option_some.comp (builder.comp (Primrec.list_length.comp Primrec.snd)
        Primrec.snd)).to₂ ?_
    intro a n
    rw [List.length_map,List.length_range,build_exact]
  exact h.comp (.const 0) .id

end BoundaryDomains.RealInput
