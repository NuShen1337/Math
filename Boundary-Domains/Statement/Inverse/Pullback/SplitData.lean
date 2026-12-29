import Statement.Inverse.Pullback.EnergyData
import Statement.Inverse.Dimension.RankData

/-! # The two columns that read the first and the remaining levels -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

structure Split (R : Type) where
  H : R
  head : Bool → R
  tail : Bool → R

def pull (f : Bool → R) (X : R) :=
  star (f false)*X*f false + star (f true)*X*f true

def slot (R : Type) [Zero R] [One R] (i j : Bool) : R :=
  if i=j then 1 else 0

def Acts (D : Scale R) (f : Bool → R) : Prop :=
  ∀ i, Bound D 1 (f i) ∧ Bound D 1 (star (f i))

variable [Algebra ℂ R]

structure Law (D : Scale R) (s r : ℝ) (W : Split R) : Prop where
  metric : Metric D
  cost : 0 ≤ r
  discount : 0 < s
  small : s < 1
  adj : star W.H = W.H
  size : Bound D 1 W.H
  top : Acts D W.head
  bot : Acts D W.tail
  first : D.Close r (pull W.head 1) 1
  second : D.Close r (pull W.tail 1) 1
  row : ∀ i j, D.Close r (W.head i*star (W.head j)+W.tail i*star (W.tail j)) (slot R i j)
  start : ∀ i, D.Close r (W.H*W.head i) (W.head i)
  advance : ∀ i, D.Close r (W.H*W.tail i) ((s:ℂ) • (W.tail i*W.H))

end BoundaryDomains.Controller
