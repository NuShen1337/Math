import Statement.Inverse.EffectiveCubic.GraphNumbering

/-! # Numbering the hub and the attachment positions along each path -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic

variable {V : Type} [Fintype V]

def pathSlot (e : V ≃ Fin (Fintype.card V)) (r : ℕ) (v : V) :
    Fin (span V r+1) :=
  ⟨r*(e v).val,Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (e v).isLt.le)⟩

abbrev Hub (D : Diagram) := Fin D.n ⊕ Bool

def hubNumber (D : Diagram) : Hub D ≃ Fin (Fintype.card (Hub D)) :=
  ((Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv).trans
    (finCongr (by simp [Hub]))

def hubGraph (D : Diagram) (r : ℕ) : SimpleGraph (Hub D × Site (span (Hub D) r)) :=
  thread (fan D.G) (pathSlot (hubNumber D) r)

@[instance_reducible] def hubRel (D : Diagram) : DecidableRel (fan D.G).Adj := by
  rintro (i|i) (j|j)
  · exact inferInstanceAs (Decidable (D.G.Adj i j))
  · exact inferInstanceAs (Decidable (j = false))
  · exact inferInstanceAs (Decidable (i = false))
  · exact inferInstanceAs (Decidable (i ≠ j))

instance pathRel (D : Diagram) (r : ℕ) : DecidableRel (hubGraph D r).Adj := by
  intro x y
  letI := hubRel D
  change Decidable ((x.1 = y.1 ∧ (mark x.2+1 = mark y.2 ∨ mark y.2+1 = mark x.2)) ∨
    (fan D.G).Adj x.1 y.1 ∧ x.2 = evenSite (pathSlot (hubNumber D) r y.1) ∧
      y.2 = evenSite (pathSlot (hubNumber D) r x.1))
  infer_instance

def pathNumber (D : Diagram) (r : ℕ) :
    Hub D × Site (span (Hub D) r) ≃
      Fin (Fintype.card (Hub D)*(span (Hub D) r+1+span (Hub D) r)) :=
  (Equiv.prodCongr (hubNumber D) (siteNumber _)).trans finProdFinEquiv

def Diagram.paths (D : Diagram) (r : ℕ) : Diagram :=
  encodeGraph (hubGraph D r) (pathNumber D r)

def Diagram.pathCost (D : Diagram) (r : ℕ) :=
  1 + Fintype.card (Hub D)*span (Hub D) r

end BoundaryDomains.CodeGraph
