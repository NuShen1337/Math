import Statement.Foundations.DiagonalGame.DiagonalSlots

/-! # Realizing the smaller of the slot count and independence number -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} {N : ℕ} {G : SimpleGraph V} {A B : Fin N → Option V}

theorem realizes_independent {s : Finset V} (hs : G.IsIndepSet s) (hn : s.card ≤ N) :
    ∃ A : Fin N → Option V, (active A A).card = s.card ∧ losses G A A = ∅ := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let A : Fin N → Option V := fun i =>
    if h : i.val < s.card then some (f ⟨i.val,h⟩).val else none
  refine ⟨A,?_,?_⟩
  · let e := Fin.castLEEmb hn
    have he : active A A = univ.image e := by
      ext i
      simp only [active,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨v,h,_⟩
        by_cases ht : i.val < s.card
        · exact ⟨⟨i.val,ht⟩,rfl⟩
        · simp [A,ht] at h
      · rintro ⟨j,rfl⟩
        have hj : (e j).val < s.card := j.isLt
        simp [A,hj]
    rw [he,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  · refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ⟨i,j⟩ h
    obtain ⟨_,hne,u,v,hu,hv,hc⟩ := mem_filter.mp h
    have hi : i.val < s.card := by
      by_contra hh
      simp [A,hh] at hu
    have hj : j.val < s.card := by
      by_contra hh
      simp [A,hh] at hv
    simp only [A,hi,hj,↓reduceDIte,Option.some.injEq] at hu hv
    subst u v
    have hdiff : (f ⟨i.val,hi⟩).val ≠ (f ⟨j.val,hj⟩).val := fun h =>
      hne (Fin.ext (congrArg (fun x : Fin s.card => x.val) (f.injective (Subtype.ext h))))
    exact hc.elim hdiff (hs (f _).property (f _).property hdiff)

theorem optimal_slots [Fintype V] (G : SimpleGraph V) (N : ℕ) :
    ∃ A : Fin N → Option V, (active A A).card = min N G.indepNum ∧ losses G A A = ∅ := by
  obtain ⟨s,hs,hc⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t,ht,hk⟩ := exists_subset_card_eq (s:=s)
    ((min_le_right N G.indepNum).trans_eq hc.symm)
  have hti : G.IsIndepSet t := fun _ hi _ hj hne => hs (ht hi) (ht hj) hne
  rw [← hk]
  exact realizes_independent hti (hk.le.trans (min_le_left _ _))

end BoundaryDomains.Diagonal
