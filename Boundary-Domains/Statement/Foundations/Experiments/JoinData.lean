import Statement.Foundations.Experiments.Model
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! # The complete join of two finite graphs -/

namespace BoundaryDomains

variable {V W : Type*}

/-- Every cross pair is an edge. -/
def graphJoin (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (Gᶜ ⊕g Hᶜ)ᶜ

end BoundaryDomains
