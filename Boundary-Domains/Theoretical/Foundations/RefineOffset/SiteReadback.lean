import Statement.Foundations.RefineOffset.ReaderNumbering

/-! # Decoding all three intervals of reader occurrences -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Reader

variable {k n : ℕ}

theorem siteId_injective : Function.Injective (siteId (k:=k)) := by
  rintro (i|⟨i,v⟩) (j|⟨j,w⟩) <;> simp [siteId,Fin.ext_iff]

theorem port_eq (j : Fin k) (v : Vertex) :
    siteId (Correction.atPair j v) = readerPort j.val v := by
  unfold Correction.atPair readerPort
  split
  · rfl
  · split <;> rfl

theorem records_iff (i : ℕ) (s : SiteId) :
    records k n i s ↔ ∃ x : Correction.Occ k n,
      (numberOccurrences k n x).val = i ∧ siteId (Correction.label x) = s := by
  constructor
  · rintro (⟨h,e⟩|⟨j,hj,a,ha,h,e⟩|⟨j,hj,x,h,e⟩)
    · exact ⟨.inl (.inl ⟨i,h⟩),rfl,e⟩
    · exact ⟨.inl (.inr (⟨j,hj⟩,⟨a,ha⟩)),h,e⟩
    · exact ⟨.inr (⟨j,hj⟩,x),h,(port_eq _ _).trans e⟩
  · rintro ⟨(a|⟨j,p,b,u⟩),h,e⟩
    · rcases a with a|⟨j,a⟩
      · subst i
        exact Or.inl ⟨a.isLt,e⟩
      · exact Or.inr (Or.inl ⟨j.val,j.isLt,a.val,a.isLt,h,e⟩)
    · exact Or.inr (Or.inr ⟨j.val,j.isLt,(p,b,u),h,(port_eq j (block p b)).symm.trans e⟩)

theorem records_at (x : Correction.Occ k n) (s : Correction.Site k) :
    records k n (numberOccurrences k n x).val (siteId s) ↔ Correction.label x = s := by
  rw [records_iff]
  constructor
  · rintro ⟨y,h,e⟩
    have hy := (numberOccurrences k n).injective (Fin.ext h)
    subst y
    exact siteId_injective e
  · intro h
    exact ⟨x,rfl,congrArg siteId h⟩

end BoundaryDomains.Effective
