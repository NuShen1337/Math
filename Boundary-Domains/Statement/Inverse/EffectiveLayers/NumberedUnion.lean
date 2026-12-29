import Statement.Inverse.EffectiveCubic.CubicDiagram

/-! # Numbered disjoint union of the two cost graphs and the neutral graph -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph

@[instance_reducible] def sumRel {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    [hg : DecidableRel G.Adj] [hh : DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj := by
  rintro (a|a) (b|b)
  · exact hg a b
  · exact isFalse (by simp)
  · exact isFalse (by simp)
  exact hh a b

def unionGraph (D₁ D₂ D₃ : Diagram) :
    SimpleGraph ((Fin D₁.n ⊕ Fin D₂.n) ⊕ Fin D₃.n) :=
  (D₁.G ⊕g D₂.G) ⊕g D₃.G

instance unionRel (D₁ D₂ D₃ : Diagram) : DecidableRel (unionGraph D₁ D₂ D₃).Adj :=
  letI := sumRel D₁.G D₂.G
  sumRel (D₁.G ⊕g D₂.G) D₃.G

def unionNumber (D₁ D₂ D₃ : Diagram) :
    ((Fin D₁.n ⊕ Fin D₂.n) ⊕ Fin D₃.n) ≃ Fin (D₁.n+D₂.n+D₃.n) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def Diagram.triple (D₁ D₂ D₃ : Diagram) : Diagram :=
  encodeGraph (unionGraph D₁ D₂ D₃) (unionNumber D₁ D₂ D₃)

/-- Add the component caps and the shift computed by the cubic conversion. -/
def Diagram.layers (D₁ D₂ D₃ : Diagram) (q₁ q₂ q₃ r : ℕ) : Diagram × ℕ :=
  let Z := (D₁.triple D₂ D₃).cubic r
  (Z.1,q₁+q₂+q₃+Z.2)

end BoundaryDomains.CodeGraph
