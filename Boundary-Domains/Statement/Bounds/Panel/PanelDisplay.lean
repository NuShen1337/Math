import Statement.Bounds.Panel.PanelVertex

/-! # The equations read from axis cliques and private incidence tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

structure Display [Fintype I] (D : Diagram I R K) (F : Coeff) (s : ℕ)
    (P : Table (Option I) d) (T : Table K d) (U : Table R d) : Prop where
  axes : Clique P
  full : ∑ i, P i = 1
  field : ∀ i, Entries F (P i)
  size : ∀ i, (P i).rank = s
  proj : ∀ j, IsProjection (T j)
  columns : ∀ j, Entries F (T j)
  height : ∀ j, (T j).rank = s
  spare : ∀ j, T j * P none = 0
  arrows : ∀ r, AxisMap (P (some (D.fromAxis r))) (P (some (D.toAxis r))) (U r)
  coeff : ∀ r, Entries F (U r)
  support : ∀ i j, D.exclude i j → P (some i) * T j = 0
  port : ∀ r σ j, D.requirePort r σ j →
    graph (P (some (D.fromAxis r))) (P (some (D.toAxis r))) (U r) σ * T j = 0

end BoundaryDomains.Bounds.Panels
