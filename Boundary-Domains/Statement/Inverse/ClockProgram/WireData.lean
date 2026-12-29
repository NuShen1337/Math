import Statement.Inverse.ClockProgram.UnitForms

/-! # A list independent of the time horizon -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

def wiring (M : Local V I J) (p : ℚ) : Wire V I J → Expr (Code V)
  | .inl i => insertExpr (fun v => liftCol false (.var (letter v))) (M.first i)
  | .inr (.inl j) => insertExpr branch (M.step j)
  | .inr (.inr (.inl i)) => cross pointer (branch i)
  | .inr (.inr (.inr (.inl q))) => difference (liftCol q (.const 1)) (.const 1)
  | .inr (.inr (.inr (.inr (.inl (i,j))))) =>
    difference (.add (rowTerm i j false) (rowTerm i j true)) (.const (slot ℚ i j))
  | .inr (.inr (.inr (.inr (.inr (q,i))))) =>
    let e := Expr.var (column q i)
    difference (.mul pointer e) (if q then .mul (.const p) (.mul e pointer) else e)

def payment (M : Local V I J) : Expr (Code V) :=
  let e := Expr.mul pointer (difference (.const 1) (.var (letter M.pay)))
  difference (difference (.mul (.adj e) e) (.var coin)) (cross (.var (token false)) (.var (token true)))

def costs (M : Local V I J) (p : ℚ) (k : ℕ) : Charges V I J k → Expr (Code V)
  | .inl _ => .const 1
  | .inr (.inl _) => .var coin
  | .inr (.inr (.inl _)) => payment M
  | .inr (.inr (.inr (_,j))) => wiring M p j

def program (M : Local V I J) (p : ℚ) (k : ℕ) (j : Charges V I J k) :=
  insertExpr twins (costs M p k j)

end BoundaryDomains.Controller
