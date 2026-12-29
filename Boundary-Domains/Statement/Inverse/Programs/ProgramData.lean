import Statement.Foundations.Experiments.Definitions

/-! # Finite rational lists on unitary tuples

Both indices are finite when we optimize. A test label and a variable
label have different types, so two tests may use the same variable.
-/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V J : Type*} {d : ℕ}

/-- A rational noncommutative polynomial with adjoints. -/
inductive Expr (V : Type*) where
  | var (i : V)
  | const (q : ℚ)
  | add (f g : Expr V)
  | mul (f g : Expr V)
  | adj (f : Expr V)

def eval (X : Table V d) : Expr V → Square d
  | .var i => X i
  | .const q => (q:ℂ) • (1 : Square d)
  | .add f g => eval X f + eval X g
  | .mul f g => eval X f * eval X g
  | .adj f => (eval X f)ᴴ

/-- A bound on all evaluations, independent of the physical order. -/
def weight : Expr V → ℝ
  | .var _ => 1
  | .const q => ‖(q:ℂ)‖
  | .add f g => weight f + weight g
  | .mul f g => weight f * weight g
  | .adj f => weight f

def Feasible (F : Coeff) (X : Table V d) : Prop :=
  ∀ v, X v ∈ unitary (Square d) ∧ ∀ i j, F.admits (X v i j)

def hsSquare (A : Square d) : ℝ := (Aᴴ * A).trace.re / d

/-- All residuals are evaluated on the same tuple at each index.
The order is allowed to vary. -/
structure HSModel (F : Coeff) (L : J → Expr V) where
  order : ℕ → ℕ
  positive : ∀ n, 0 < order n
  assign : ∀ n, Table V (order n)
  feasible : ∀ n, Feasible F (assign n)
  limit : ∀ j, Tendsto (fun n => hsSquare (eval (assign n) (L j))) atTop (𝓝 0)

variable [Fintype J]

def numerator (L : J → Expr V) (t : ℝ) (X : Table V d) : ℕ :=
  ∑ j, badCount (eval X (L j)) t

def charges (F : Coeff) (L : J → Expr V) (d : ℕ) (t : ℝ) : Set ℕ :=
  {c | ∃ X : Table V d, Feasible F X ∧ numerator L t X = c}

def price (F : Coeff) (L : J → Expr V) (d : ℕ) (t : ℝ) : ℝ :=
  ((sInf (charges F L d t) : ℕ) : ℝ) / d

def best (F : Coeff) (L : J → Expr V) (t : ℝ) : ℝ :=
  sInf {x | ∃ d, 0 < d ∧ price F L d t = x}

def limiting (F : Coeff) (L : J → Expr V) : ℝ :=
  sSup {x | ∃ t, 0 < t ∧ best F L t = x}

end BoundaryDomains.Program
