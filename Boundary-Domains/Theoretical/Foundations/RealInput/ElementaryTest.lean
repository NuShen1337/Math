import Theoretical.Foundations.RealInput.ClearingFractions
import Theoretical.Foundations.RealInput.ElementaryPrinter
import Theoretical.Foundations.Oracle.AtomLogic

/-! # Computing the existential equality tested by the decision procedure -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

theorem parts_prior {x j : ℕ} (h : j < x) :
    ((List.range x).map partsWord).getD j ([],[],[]) = partsWord j := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range]
  · simp
  · exact h

theorem parts_row_exact (n : ℕ) :
    partsRow n ((List.range n).map partsWord) = partsWord n := by
  cases n with
  | zero => rfl
  | succ n =>
    have hl : n.unpair.2.unpair.1 < n+1 :=
      Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    have hr : n.unpair.2.unpair.2 < n+1 :=
      Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
    rw [partsRow]
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,parts_prior hl,parts_prior hr]
    conv_rhs => rw [partsWord,parts]
    split_ifs <;> rfl

theorem parts_prim : Primrec partsWord := by
  have h : Primrec₂ (fun _ : ℕ => partsWord) := by
    refine Primrec.nat_strong_rec _ (g := fun _ t => some (partsRow t.length t))
      (Primrec.option_some.comp (partsRow_prim.comp (Primrec.list_length.comp Primrec.snd)
        Primrec.snd)).to₂ ?_
    intro a n
    rw [List.length_map,List.length_range,parts_row_exact]
  exact h.comp (.const 0) .id

theorem cleared_equation (n : ℕ) :
    finiteEquality (parts n).1 (parts n).2.1 ↔ ZeroExists (read n) := by
  rw [finiteEquality_iff,equation_iff]
  apply exists_congr
  intro v
  obtain ⟨h,hv⟩ := (parts_correct n).2.2.2 v
  rw [← sub_eq_zero,← hv,mul_eq_zero,or_iff_left h.ne']
  rfl

theorem cleared_test (d : Bits × Bits → Bool) (hd : Computable d)
    (he : ∀ p q : Arithmetic, elementary p → elementary q →
      (d (text p,text q) = true ↔ finiteEquality p q)) :
    Computes Zero (fun i : ℕ => ZeroExists (read i)) := by
  have hw := hd.comp ((Primrec.fst.comp parts_prim).pair
    (Primrec.fst.comp (Primrec.snd.comp parts_prim))).to_comp
  have hc := Computable.cond hw (Computable.const (0:ℕ)) (Computable.const 1)
  apply (Run.of_computable hc).ext
  intro i
  have h := (he _ _ (parts_correct i).1 (parts_correct i).2.1).trans (cleared_equation i)
  simp only [partsWord,flag,Bool.cond_eq_ite,h]

end BoundaryDomains.RealInput
