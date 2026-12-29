import Statement.Bounds.Panel.PanelVertex

/-! # A finite simple graph with an axis clique and six named partitions per reader -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

def directed (D : Diagram I R K) (x y : Node I R K) : Prop :=
  (∃ i j, i ≠ j ∧ x = rail i ∧ y = rail j) ∨
  (∃ l v w, Reader.edge v w ∧ x = place D l v ∧ y = place D l w) ∨
  (∃ i j, D.exclude i j ∧ x = rail (some i) ∧ y = test j) ∨
  (∃ r σ j, D.requirePort r σ j ∧ x = answer r σ ∧ y = test j)

def net (D : Diagram I R K) : SimpleGraph (Node I R K) :=
  SimpleGraph.fromRel (directed D)

def closedNet (D : Diagram I R K) (u v : K) : SimpleGraph (Node I R K) :=
  SimpleGraph.fromRel fun x y => directed D x y ∨ (x = test u ∧ y = test v)

structure Full [Fintype I] (D : Diagram I R K) (F : Coeff) (X : Table (Node I R K) d) : Prop where
  fits : Fits F (net D).Adj 0 X
  main : totalRank (X ∘ rail) = d
  parts : ∀ l p, totalRank (X ∘ place D l ∘ Reader.block p) = d

end BoundaryDomains.Bounds.Panels
