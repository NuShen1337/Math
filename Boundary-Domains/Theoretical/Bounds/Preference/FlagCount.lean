import Theoretical.Bounds.Preference.OuterFace
import Mathlib.Algebra.Field.ZMod

/-! # Counting incident pairs modulo two -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}

theorem parity_count {P : Type} [Fintype P] (p : P → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ZMod 2) else 0) = ((univ.filter p).card : ZMod 2) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

variable [Fintype I] [Fintype T]

theorem cell_parity (P : Label I T) (hn : cell u P → P.1.image c ≠ P.2) (a : I) :
    (∑ Q, if cell u P ∧ face u c a Q ∧ side P Q then (1 : ZMod 2) else 0) = 0 := by
  rw [parity_count]
  obtain ⟨X,C⟩ := P
  by_cases h : ∃ Q, cell u (X,C) ∧ face u c a Q ∧ side (X,C) Q
  · obtain ⟨Q,hp,hf,hs⟩ := h
    obtain ⟨ha,x,hx,he⟩ := has_deletion (hn hp) hf hs
    obtain ⟨R,S,hne,hiff⟩ := either_face hp (hn hp) ha hx he
    have ht : (univ.filter fun Q => cell u (X,C) ∧ face u c a Q ∧ side (X,C) Q) = {R,S} := by
      ext Q
      simp only [mem_filter,mem_univ,true_and,hp,hiff,mem_insert,mem_singleton]
    rw [ht,card_pair hne]
    decide
  have ht : (univ.filter fun Q => cell u (X,C) ∧ face u c a Q ∧ side (X,C) Q) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun Q hQ => h ⟨Q,(mem_filter.mp hQ).2⟩)
  rw [ht,card_empty,Nat.cast_zero]

theorem face_parity [Nonempty T] (hu : ∀ i, Function.Injective (u i))
    (c : T → I) (a : I) (Q : Label I T) :
    (∑ P, if cell u P ∧ face u c a Q ∧ side P Q then (1 : ZMod 2) else 0) =
      if Q = (∅,{a}) then 1 else 0 := by
  by_cases he : Q = (∅,{a})
  · subst Q
    simp only [zero_face,true_and,ite_true,eq_self]
    rw [parity_count,outer_neighbor u a hu,Nat.cast_one]
  rw [ite_eq_right he]
  by_cases hf : face u c a Q
  · obtain ⟨Y,D⟩ := Q
    have hy : Y.Nonempty := by_contradiction fun h => he (empty_faces hf h)
    simp only [hf,true_and]
    rw [parity_count,two_neighbors hu hf.1 hf.2.1 hy]
    decide
  simp [hf]

theorem balanced [Nonempty I] [Nonempty T] (hu : ∀ i, Function.Injective (u i))
    (c : T → I) : ∃ X C, dominant u X C ∧ C.card = X.card ∧ X.image c = C := by
  by_contra! hn
  obtain ⟨a⟩ := ‹Nonempty I›
  have ht := Finset.sum_comm (s:=univ) (t:=univ)
    (f:=fun P Q => if cell u P ∧ face u c a Q ∧ side P Q then (1 : ZMod 2) else 0)
  have hc (P : Label I T) := cell_parity (u:=u) (c:=c) P
    (fun h => hn P.1 P.2 h.1 h.2) a
  simp only [hc,face_parity hu,sum_const_zero,sum_ite_eq',mem_univ,ite_true] at ht
  exact zero_ne_one ht

end BoundaryDomains.Bounds.Preference
