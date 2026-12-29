import Theoretical.Foundations.Alternation.ClockEdges

import Statement.Foundations.Alternation.FoldData

/-! # The designated blocks form a section of the opening map -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

theorem recognized (X : SimpleGraph (Fin n)) (i : Fin n) : output X (start X i) = true := by
  exact decide_eq_true ⟨i,rfl⟩

theorem rejected (X : SimpleGraph (Fin n)) (x : Word (Slot n))
    (h : ∀ i, x (test i) = false) : output X x = false := by
  unfold output
  apply decide_eq_false
  rintro ⟨i,rfl⟩
  have hh : decide (i = i) = false := h i
  simp at hh

theorem endpoint_bits (X : SimpleGraph (Fin n)) :
    output X (fun _ => false) = false ∧ output X (fun _ => true) = false := by
  refine ⟨rejected X _ (fun _ => rfl),?_⟩
  unfold output
  apply decide_eq_false
  rintro ⟨i,h⟩
  have hh : true = decide (i ≠ i ∧ ¬ X.Adj i i) := congrFun h (mark i)
  simp at hh

theorem paired (X : SimpleGraph (Fin n)) (i : Fin n) :
    Legal (rules n) (output X) (start X i,stop i) := by
  refine ⟨?_,start_stop X le_rfl,?_,?_⟩
  · unfold start stop
    exact earlier (by omega) (by omega)
  · simp [recognized,(endpoint_bits X).1]
  · exact (rejected X (stop i) (fun _ => rfl)).trans (endpoint_bits X).1.symm

theorem forward_pair (X : SimpleGraph (Fin n)) {i j : Fin n} (h : i < j)
    (he : ¬ X.Adj i j) :
    Before (R := rules n) (g := output X) ⟨_,paired X i⟩ ⟨_,paired X j⟩ := by
  refine ⟨?_,(start_comparison X h).mpr he,start_stop X h.le,stop_start X h,stop_stop h⟩
  change toLex (stop i) < toLex (start X j)
  unfold stop start
  exact earlier (by omega) (by omega)

theorem section_map (X : SimpleGraph (Fin n)) :
    ∃ f : Xᶜ →g (encoded X)ᶜ, ∀ i, (f i).val = (start X i,stop i) := by
  let f : Fin n → Blocks X := fun i => ⟨_,paired X i⟩
  refine ⟨⟨f,?_⟩,fun _ => rfl⟩
  intro i j h
  obtain ⟨hne,he⟩ := (X.compl_adj _ _).mp h
  refine ((encoded X).compl_adj _ _).mpr ⟨?_,?_⟩
  · exact fun hh => hne (start_injective X (congrArg (fun B : Blocks X => B.val.1) hh))
  · intro hc
    rcases lt_or_gt_of_ne hne with hi|hi
    · exact hc.2.1 (forward_pair X hi he)
    · exact hc.2.2 (forward_pair X hi (fun e => he e.symm))

end BoundaryDomains.Flips
