import Statement.Inverse.EffectiveOrder.DecodeInputs
import Statement.Inverse.EffectiveSharp.OrderedIndex

/-! # A computable order for the labels of the input equations -/

namespace BoundaryDomains.Short

variable {V J : Type}

@[instance_reducible] def byCode (J : Type) [Fintype J] [Encodable J] : IndexOrder J where
  entries := List.ofFn (Compiler.orderedIndex J).symm
  perm := by
    apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).mpr
    · intro j
      simp [List.mem_ofFn]
      exact (Compiler.orderedIndex J).symm.surjective j
    · exact List.nodup_ofFn.mpr (Compiler.orderedIndex J).symm.injective

def wireIndex [Fintype V] [Fintype J] [Encodable V] [Encodable J]
    (S : J → Network V) (c : ∀ j, Encodable (S j).Aux) :
    (V ⊕ Bundle S) ≃ Fin (Fintype.card (V ⊕ Bundle S)) := by
  letI := bundleCode S c
  exact Compiler.orderedIndex _

end BoundaryDomains.Short
