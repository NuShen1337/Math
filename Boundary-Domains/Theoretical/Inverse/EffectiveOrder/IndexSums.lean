import Statement.Inverse.EffectiveOrder.IndexOrder

/-! # Reordering a finite sum and counting its terms -/

namespace BoundaryDomains.Short

variable {I M : Type} [Fintype I] [IndexOrder I]

theorem sum_indices [AddCommMonoid M] (f : I → M) :
    ((indices I).map f).sum = ∑ i, f i := by
  rw [indices, (IndexOrder.perm (I := I) |>.map f).sum_eq, Finset.sum_map_toList]

theorem length_indices (I : Type) [Fintype I] [IndexOrder I] :
    (indices I).length = Fintype.card I := by
  rw [indices, (IndexOrder.perm (I := I)).length_eq, Finset.length_toList, Finset.card_univ]

end BoundaryDomains.Short
