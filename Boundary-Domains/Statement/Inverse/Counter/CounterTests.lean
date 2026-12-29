import Statement.Inverse.Counter.SelectorData

/-! # The finite local program for an autonomous instruction stream -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

variable [DecidableEq Q] [DecidableEq K]

def command (C : Machine Q K) (b : Q × Bool) : Ctrl Q K → Signal Q K V
  | .inl q => .const (if q=C.target b then 1 else 0)
  | .inr i => .mul (.const (C.gain b i)) (now (register (.inr i)))

def rowExpr (C : Machine Q K) (T : TableCode Q V J) (b : Q × Bool) : Ctrl Q K ⊕ J → Signal Q K V
  | .inl i => difference (.var (true,register i)) (command C b i)
  | .inr j => rename memPair (T b j)

def panel (C : Machine Q K) (T : TableCode Q V J) (v : V) :
    Local (Panel Q K V) (Ctrl Q K) (Tests Q K J) where
  pay := storeAt v
  first := fun i => difference (.var (register i)) (.const (stateValue (C.state 0) i))
  step
    | .inl i => checkBit i
    | .inr (b,j) => .mul (rowExpr C T b j) (selector C b)

def allowance [Fintype I] (f : I → Expr V) : ℕ := 1+∑ i, (expense (f i)+2)

def sizeCode [Fintype Q] [Fintype K] [Fintype J] (C : Machine Q K) (T : TableCode Q V J)
    (v : V) : ℕ := allowance (panel C T v).step

end BoundaryDomains.Controller
