import Statement.Bounds.Geometry.Definitions

/-! # Spans for hard groups of columns -/

noncomputable section
namespace BoundaryDomains.Bounds

variable {K : Type} [RCLike K] {V W : Type*} {d : ℕ} {r : V → ℕ}

/-- The range of a group includes every column, even when its vertex
is incident to no soft test. -/
def groupSpan (X : Frames K d r) (g : V → W) (w : W) :
    Submodule K (EuclideanSpace K (Fin d)) :=
  Submodule.span K {x | ∃ v, g v = w ∧ ∃ j, x = WithLp.toLp 2 ((X v).col j)}

def groupRank (X : Frames K d r) (g : V → W) (w : W) : ℕ :=
  Module.finrank K (groupSpan X g w)

end BoundaryDomains.Bounds
