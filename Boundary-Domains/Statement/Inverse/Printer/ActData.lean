import Statement.Inverse.Printer.PrintCode

/-! # The finite instructions on the matrix registers -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

abbrev Form := Expr (Cell Aux)

def get (a : Aux) : Form := .var (.inr a)
def arg (i : Core) : Form := .var (.inl i)

def gauge : Form :=
  .mul (.const (1/4)) (.add (.add (.const 2) (arg keyV)) (.adj (arg keyV)))

def lookup (x v : Form) : Form :=
  .mul (.mul (arg keyP) (.mul (.mul (.adj x) v) x)) (arg keyP)

def sense (a : Aux) : Form := lookup (get a) gauge

def raised : Form :=
  .mul (.mul (get .power) (sense .power)) (.adj (get .power))

def feed : Aux → ℚ
  | .avg | .total => 0
  | _ => 1

def changeCell : Action → Aux → Form
  | .clear, .x | .clear, .y | .clear, .z | .clear, .rate => .const 1
  | .incX, .x => .mul (get .x) (arg keyZ)
  | .incY, .y => .mul (get .y) (arg keyZ)
  | .incZ, .z => .mul (get .z) (arg keyZ)
  | .halve, .rate => .mul (get .rate) (.const (1/2))
  | .reset, .mass => .const 1
  | .reset, .avg => .const 0
  | .take, .mass => .mul (get .mass) (.const (1/2))
  | .take, .avg => .mul (.const (1/2)) (.add (get .avg) (.mul (get .mass) (sense .x)))
  | .post, .power => .mul (get .power) (arg keyZ)
  | .post, .total => .add (get .total) raised
  | _, a => get a

def checkCell : Action → Form
  | .shift => .mul (.mul (arg keyP) (get .x)) (arg keyP)
  | .square => difference (sense .x) (.mul (sense .x) (sense .x))
  | .edge => .mul (sense .x) (sense .y)
  | .question => difference (.mul (get .mass) (arg keyP)) (get .avg)
  | .certify =>
    let C := lookup (get .z) (arg keyV)
    let B := Expr.mul (sense .x) (sense .y)
    difference (.add (.mul (.adj C) C) (.mul (.adj B) B)) (.mul (get .rate) (arg keyP))
  | _ => .const 0

def instruction (graph : Bool) (a : Mark) : Op Aux :=
  ⟨a.beginRow,a.endRow,feed,changeCell a.act,checkCell a.act,
    if graph then get .total else arg keyP⟩

def convert (graph : Bool) (f : ℕ → Mark) (t : ℕ) := instruction graph (f t)

def emit (graph : Bool) (a : Q × Bool → Mark) (b : Q × Bool) := instruction graph (a b)

end BoundaryDomains.Controller
