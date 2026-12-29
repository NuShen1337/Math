import Statement.Inverse.RateClock.LadderData

/-! # A finite rational list with four tests per binary stage and one closing test -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

def entry (i : Fin (h+1)) (a b : Bool) : Expr (Wire h) :=
  rename (fun c => (i,c)) (entryTerm a b)

def valueExpr (i : Fin (h+1)) : Expr (Wire h) := defectExpr (.var (i,0))

def part (i : Fin (h+1)) (s : Sides) (a : Bool) : Expr (Wire h) :=
  .mul (.mul (entry i s.1 a) (valueExpr i)) (.adj (entry i s.2 a))

def test (i : Fin h) (s : Sides) : Expr (Wire h) :=
  difference (.add (part i.castSucc s false) (part i.castSucc s true))
    (if s.1=s.2 then (if s.1 then valueExpr i.succ else .const 1) else .const 0)

def ladder (h k : ℕ) (r : ℚ) : Tests h → Expr (Wire h)
  | .inl _ => difference (valueExpr (Fin.last h)) (.mul (.const r) (power (valueExpr 0) k))
  | .inr (i,s) => test i s

end BoundaryDomains.Rates
