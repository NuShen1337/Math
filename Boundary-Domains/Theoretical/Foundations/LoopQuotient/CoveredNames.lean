import Theoretical.Foundations.LoopQuotient.SelectVisit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Find

/-! # The surviving occurrences enumerate the covered set exactly once -/

namespace BoundaryDomains.Bounded

open scoped Classical

variable {n : ℕ} {V : Type} {name : Fin n → V} {q : ℕ → ℕ → Prop}

theorem first_occurrence (cover : Function.Surjective name)
    (heq : ∀ i j : Fin n, q i.val j.val ↔ name i = name j) (v : V) :
    ∃ i : Fin n, firstVisit q i.val ∧ name i = v := by
  have hex : ∃ i : ℕ, ∃ hi : i < n, name ⟨i,hi⟩ = v := by
    obtain ⟨i,rfl⟩ := cover v
    exact ⟨i.val,i.isLt,rfl⟩
  obtain ⟨hi, h⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex,hi⟩,?_,h⟩
  intro j hj hq
  have hjn : j < n := lt_trans hj hi
  exact Nat.find_min hex hj ⟨hjn, ((heq ⟨Nat.find hex,hi⟩ ⟨j,hjn⟩).mp hq).symm.trans h⟩

theorem covered_numbering (cover : Function.Surjective name)
    (heq : ∀ i j : Fin n, q i.val j.val ↔ name i = name j) :
    ∃ e : V ≃ Fin (labelCount q n), ∀ i,
      e.symm i = name ⟨labelAt q n i.val,(labelAt_spec i.isLt).1⟩ := by
  let pos (i : Fin (labelCount q n)) : Fin n := ⟨_, (labelAt_spec i.isLt).1⟩
  let f := fun i => name (pos i)
  have hpos (i : Fin (labelCount q n)) : firstVisit q (pos i).val ∧
      labelCount q (pos i).val = i.val := (labelAt_spec i.isLt).2
  have hinj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy (pos i).val (pos j).val with hlt | he | hgt
    · exact ((hpos j).1 _ hlt ((heq _ _).mpr h.symm)).elim
    · apply Fin.ext
      rw [← (hpos i).2, ← (hpos j).2, he]
    · exact ((hpos i).1 _ hgt ((heq _ _).mpr h)).elim
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨i,hf,rfl⟩ := first_occurrence cover heq v
    let j : Fin (labelCount q n) := ⟨_,hf.increases i.isLt⟩
    exact ⟨j,congrArg name (Fin.ext (hf.label_eq i.isLt))⟩
  exact ⟨(Equiv.ofBijective f ⟨hinj,hsurj⟩).symm,fun _ => rfl⟩

end BoundaryDomains.Bounded
