import Statement.Foundations.Correction.CorrectionData
import Statement.Foundations.EffectiveGraphs.GraphCombinators

/-! # Natural labels for the variable frame and its identical readers -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Reader

abbrev ReaderCell (n : ℕ) := Prompt × Slot × Fin n

def readerWidth (n : ℕ) := Fintype.card (ReaderCell n)

def cellIndex (n : ℕ) : ReaderCell n ≃ Fin (readerWidth n) :=
  Fintype.equivFin _

def occurrenceCount (k n : ℕ) := (n-4) + k*n + k*readerWidth n

def numberOccurrences (k n : ℕ) : Correction.Occ k n ≃ Fin (occurrenceCount k n) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
    ((Equiv.prodCongr (Equiv.refl _) (cellIndex n)).trans finProdFinEquiv)).trans
      finSumFinEquiv

def readerGraph (k n : ℕ) := label (Correction.graph k n) (numberOccurrences k n)

abbrev SiteId := ℕ × Option Vertex

def siteId {k : ℕ} : Correction.Site k → SiteId
  | .inl i => (i.val,none)
  | .inr (i,v) => (i.val,some v)

def readerPort (j : ℕ) (v : Vertex) : SiteId :=
  if v = Correction.selected false then (0,none)
  else if v = Correction.selected true then (j+1,none)
  else (j,some v)

/-- Three consecutive intervals encode the shortened axis, the other
frame axes, and the copies of local reader cells. -/
def records (k n i : ℕ) (s : SiteId) : Prop :=
  (i < n-4 ∧ (0,none) = s) ∨
  (∃ j < k, ∃ a < n, n-4 + (a + n*j) = i ∧ (j+1,none) = s) ∨
  ∃ j < k, ∃ x : ReaderCell n,
    n-4 + k*n + ((cellIndex n x).val + readerWidth n*j) = i ∧
    readerPort j (block x.1 x.2.1) = s

def joinsSites (k n i j : ℕ) : Prop :=
  (∃ u ≤ k, ∃ v ≤ k, u ≠ v ∧ records k n i (u,none) ∧ records k n j (v,none)) ∨
    ∃ a < k, ∃ x y : Vertex, edge x y ∧ records k n i (readerPort a x) ∧
      records k n j (readerPort a y)

end BoundaryDomains.Effective
