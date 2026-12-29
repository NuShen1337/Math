import Statement.Inverse.EffectiveCubic.GraphNumbering
import Statement.Inverse.EffectiveCubic.RingScan

/-! # Numbered spare incidences and one port copy at each incidence -/

namespace BoundaryDomains.CodeGraph

open SimpleGraph Cubic

variable {n : ℕ}

abbrev Spare (D : Diagram) := Σ i, Fin (3-D.G.degree i)

def socketIndex (D : Diagram) : Socket D.G ≃ Fin (Fintype.card (Spare D)) :=
  let e : Socket D.G ≃ Spare D :=
    Equiv.cast (by
      unfold Socket Spare
      congr 1
      funext i
      congr 3
      exact Subsingleton.elim _ _)
  e.trans (numerate _)

@[instance_reducible] def socketEq (D : Diagram) : DecidableEq (Socket D.G) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  apply decidable_of_iff (a = b ∧ i.val = j.val)
  constructor
  · rintro ⟨rfl,h⟩
    rw [Fin.ext h]
  rintro h
  cases h
  exact ⟨rfl,rfl⟩

def plugged (D : Diagram) (M : Pairs n) : SimpleGraph (Completion D.G (Site n)) :=
  joinPorts D.G (withPairs M) (port n)

instance plugsRel (D : Diagram) (M : Pairs n) : DecidableRel (plugged D M).Adj := by
  rintro (a|a) (b|b)
  · exact inferInstanceAs (Decidable (D.G.Adj a b))
  · exact inferInstanceAs (Decidable (b.1.1 = a ∧ b.2 = port n))
  · exact inferInstanceAs (Decidable (a.1.1 = b ∧ a.2 = port n))
  letI := socketEq D
  letI := pairRel M
  exact inferInstanceAs (Decidable (a.1 = b.1 ∧ (withPairs M).Adj a.2 b.2))

def plugNumber (D : Diagram) (n : ℕ) :
    Completion D.G (Site n) ≃ Fin (D.n + Fintype.card (Spare D)*(n+1+n)) :=
  let f := (Equiv.prodCongr (socketIndex D) (siteNumber n)).trans finProdFinEquiv
  (Equiv.sumCongr (Equiv.refl _) f).trans finSumFinEquiv

def Diagram.seal (D : Diagram) (M : Pairs n) : Diagram :=
  encodeGraph (plugged D M) (plugNumber D n)

def Diagram.plugCost (D : Diagram) (n : ℕ) := Fintype.card (Spare D)*n

end BoundaryDomains.CodeGraph
