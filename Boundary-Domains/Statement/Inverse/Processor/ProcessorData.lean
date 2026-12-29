import Statement.Inverse.Processor.Registers

/-! # A segment uses a fixed verification table and an auxiliary memory -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

abbrev Cell (V : Type) := Core ⊕ V
abbrev Bus (V : Type) := Option (Cell V)
abbrev Lines (V : Type) := Core ⊕ V ⊕ Cell V ⊕ Bool

structure Op (V : Type) where
  begins : Bool
  ends : Bool
  seed : V → ℚ
  update : V → Expr (Cell V)
  test : Expr (Cell V)
  amount : Expr (Cell V)

def Op.change (o : Op V) : Cell V → Expr (Cell V)
  | .inl i => .var (.inl i)
  | .inr j => o.update j

def Op.give (o : Op V) : Expr (Cell V) := if o.ends then o.amount else .const 0

def core (f : Cell V → R) (i : Core) := f (.inl i)

def dataAt (f : Bus V → R) (i : Cell V) := f (some i)

def Op.load [Algebra ℂ R] (o : Op V) (g : Core → R) : Cell V → R
  | .inl i => g i
  | .inr j => scalar (o.seed j)

def formula (v : Expr (Cell V)) := rename (fun i => (false,some i)) v

def rules (o : Op V) : Lines V → Expr (Bool × Bus V)
  | .inl none =>
    let a := Expr.var (false,some (.inl keyP))
    difference (.mul a (.adj a)) a
  | .inl (some i) =>
    let a := Expr.var (false,some (.inl (some i)))
    difference (.mul (.adj a) a) (.const 1)
  | .inr (.inl i) =>
    if o.begins then difference (.var (false,some (.inr i))) (.const (o.seed i)) else .const 0
  | .inr (.inr (.inl i)) =>
    if o.ends then .const 0 else difference (.var (true,some i)) (formula (o.change i))
  | .inr (.inr (.inr false)) => formula o.test
  | .inr (.inr (.inr true)) => difference (.var (false,none)) (formula o.give)

def decoder (f : Q × Bool → Op V) : TableCode Q (Bus V) (Lines V) := fun b => rules (f b)

def schedule [DecidableEq K] (C : Machine Q K) (f : Q × Bool → Op V) (t : ℕ) := f (C.line t)

end BoundaryDomains.Controller
