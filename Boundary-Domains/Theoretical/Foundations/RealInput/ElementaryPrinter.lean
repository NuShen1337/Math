import Statement.Foundations.RealInput.ElementaryParts
import Theoretical.Foundations.RealInput.WordLiterals

/-! # A primitive recursive printer using only zero, one, addition and multiplication -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

theorem sumWord_prim : Primrec₂ sumWord :=
  (append_word (append_const [true,false] Primrec.fst) Primrec.snd).to₂

theorem mulWord_prim : Primrec₂ mulWord :=
  (append_word (append_const [true,true] Primrec.fst) Primrec.snd).to₂

theorem ones_prim : Primrec (fun n => text (ones n)) := by
  have h : Primrec₂ (fun (_ : ℕ) (u : Bits) => sumWord u (text (.rational 1))) :=
    (sumWord_prim.comp Primrec.snd (.const _)).to₂
  apply (Primrec.id.nat_iterate (.const (text (.rational 0))) h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem parts_ops :
    Primrec₂ (plusParts sumWord mulWord) ∧ Primrec₂ (timesParts sumWord mulWord) := by
  have hl : Primrec (fun z : RatioParts Bits × RatioParts Bits => z.1) := .fst
  have hr : Primrec (fun z : RatioParts Bits × RatioParts Bits => z.2) := .snd
  have a := Primrec.fst.comp hl
  have b := Primrec.fst.comp (Primrec.snd.comp hl)
  have c := Primrec.snd.comp (Primrec.snd.comp hl)
  have i := Primrec.fst.comp hr
  have j := Primrec.fst.comp (Primrec.snd.comp hr)
  have k := Primrec.snd.comp (Primrec.snd.comp hr)
  exact ⟨((sumWord_prim.comp (mulWord_prim.comp a k) (mulWord_prim.comp i c)).pair
    ((sumWord_prim.comp (mulWord_prim.comp b k) (mulWord_prim.comp j c)).pair
      (mulWord_prim.comp c k))).to₂,
    ((sumWord_prim.comp (mulWord_prim.comp a i) (mulWord_prim.comp b j)).pair
      ((sumWord_prim.comp (mulWord_prim.comp a j) (mulWord_prim.comp b i)).pair
        (mulWord_prim.comp c k))).to₂⟩

theorem partsRow_prim : Primrec₂ partsRow := by
  have hn : Primrec (fun z : ℕ × List (RatioParts Bits) => z.1) := .fst
  have hm := Primrec.nat_sub.comp hn (.const 1)
  have ht := at_left hm
  have hu := at_right hm
  have hs : Primrec (fun z : ℕ × List (RatioParts Bits) => z.2) := .snd
  have hl := (Primrec.list_getD ([],[],[])).comp hs (at_left hu)
  have hr := (Primrec.list_getD ([],[],[])).comp hs (at_right hu)
  have hk := append_const [false,false] (bit_field.comp (key_digits.comp hu))
  have hx := (ones_prim.comp (at_left hu)).pair
    ((ones_prim.comp (at_left (at_right hu))).pair
      (ones_prim.comp (Primrec.succ.comp (at_right (at_right hu)))))
  exact (Primrec.ite (Primrec.eq.comp hn (.const 0)) (.const (partsWord 0))
    (Primrec.ite (Primrec.eq.comp ht (.const 0))
      (hk.pair (.const (text (.rational 0),text (.rational 1))))
      (Primrec.ite (Primrec.eq.comp ht (.const 1)) hx
        (Primrec.ite (Primrec.eq.comp ht (.const 2))
          (parts_ops.1.comp hl hr) (parts_ops.2.comp hl hr))))).to₂

end BoundaryDomains.RealInput
