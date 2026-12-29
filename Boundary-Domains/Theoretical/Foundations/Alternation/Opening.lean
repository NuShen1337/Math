import Theoretical.Foundations.Alternation.Distinguished

/-! # Every legal block maps to its unique opening vertex -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {X : SimpleGraph (Fin n)} {B C : Blocks X}

theorem opening (B : Blocks X) : ∃! i, B.val.1 = start X i := by
  have h := B.property.2.2.1
  rw [(endpoint_bits X).1] at h
  have ht : output X B.val.1 = true := by simpa using h
  obtain ⟨i,hi⟩ := of_decide_eq_true ht
  exact ⟨i,hi,fun _ hj => start_injective X (hj.symm.trans hi)⟩

theorem opening_lt {i j : Fin n} (hi : B.val.1 = start X i) (hj : C.val.1 = start X j)
    (h : Before B C) : i < j := by
  have ht := lt_trans B.property.1 h.1
  rw [hi,hj] at ht
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact hl
  · exact (lt_irrefl _ ht).elim
  unfold start at ht
  exact (ht.not_gt (earlier (by omega) (by omega))).elim

theorem opening_nonedge {i j : Fin n} (hi : B.val.1 = start X i) (hj : C.val.1 = start X j)
    (h : Before B C) : Xᶜ.Adj i j := by
  have ht := opening_lt hi hj h
  have he := h.2.1
  rw [hi,hj] at he
  exact (X.compl_adj _ _).mpr ⟨ht.ne,(start_comparison X ht).mp he⟩

theorem opening_map (X : SimpleGraph (Fin n)) :
    ∃ π : (encoded X)ᶜ →g Xᶜ, ∀ B, B.val.1 = start X (π B) := by
  choose p hp using fun B : Blocks X => (opening B).exists
  refine ⟨⟨p,?_⟩,hp⟩
  intro B C hc
  obtain ⟨hne,h⟩ := ((encoded X).compl_adj _ _).mp hc
  by_cases hb : Before B C
  · exact opening_nonedge (hp B) (hp C) hb
  by_cases hb' : Before C B
  · exact (opening_nonedge (hp C) (hp B) hb').symm
  exact (h ⟨hne,hb,hb'⟩).elim

theorem retract (X : SimpleGraph (Fin n)) :
    ∃ (f : Xᶜ →g (encoded X)ᶜ) (π : (encoded X)ᶜ →g Xᶜ),
      Function.LeftInverse π f ∧ (∀ B, B.val.1 = start X (π B)) ∧
      ∀ i, (f i).val = (start X i,stop i) := by
  obtain ⟨f,hf⟩ := section_map X
  obtain ⟨π,hπ⟩ := opening_map X
  exact ⟨f,π,fun i => start_injective X ((hπ (f i)).symm.trans (congrArg Prod.fst (hf i))),hπ,hf⟩

end BoundaryDomains.Flips
