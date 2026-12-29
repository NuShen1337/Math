import Statement.Inverse.Shortening.GateData

/-! # A choice of order for a finite list of equations -/

namespace BoundaryDomains.Short

/-- The order affects the arrangement of a circuit but not the estimates.
For a numbered input the prescribed order is the ordinary order on its indices. -/
class IndexOrder (I : Type) [Fintype I] where
  entries : List I
  perm : entries.Perm Finset.univ.toList

noncomputable instance (priority := low) unorderedIndex (I : Type) [Fintype I] :
    IndexOrder I := ⟨Finset.univ.toList, List.Perm.refl _⟩

instance numberedIndex (n : ℕ) : IndexOrder (Fin n) where
  entries := List.finRange n
  perm := by
    exact List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      (Finset.nodup_toList Finset.univ) |>.mpr (by simp)

def indices (I : Type) [Fintype I] [IndexOrder I] : List I :=
  IndexOrder.entries

end BoundaryDomains.Short
