import Statement.Foundations.FiniteDecision.InvPresentation

/-! # A fixed four-equation stencil for all bounded inversion inputs -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

inductive Kind where
  | commute | one | plus | inv
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.commute,.one,.plus,.inv}
  complete := by intro x; cases x <;> simp

inductive Port where
  | left | right | unit | augend | addend | total | input | inverse
  deriving DecidableEq

instance : Fintype Port where
  elems := {.left,.right,.unit,.augend,.addend,.total,.input,.inverse}
  complete := by intro x; cases x <;> simp

def laws : Kind → Expr Port
  | .commute => FiniteTest.difference (.mul (.var .left) (.var .right))
      (.mul (.var .right) (.var .left))
  | .one => FiniteTest.difference (signal .unit) (.const 1)
  | .plus => FiniteTest.difference (.add (signal .augend) (signal .addend)) (signal .total)
  | .inv => FiniteTest.difference (.mul (signal .input) (signal .inverse)) (.const 1)

abbrev Index (V J : Type) := FiniteTest.Test V J

abbrev Primary (V : Type) := Option V ⊕ Unit

def idle : Port → Primary V
  | .total => .inr ()
  | _ => .inl none

def insertion : Clause V → Port → Primary V
  | .one i, .unit => .inl (some i)
  | .plus i _ _, .augend => .inl (some i)
  | .plus _ j _, .addend => .inl (some j)
  | .plus _ _ k, .total => .inl (some k)
  | .inv i _, .input => .inl (some i)
  | .inv _ j, .inverse => .inl (some j)
  | _,p => idle p

def clauseKind : Clause V → Kind
  | .one _ => .one
  | .plus _ _ _ => .plus
  | .inv _ _ => .inv

def choice (q : J → Clause V) : Index V J → Kind
  | .inl _ => .commute
  | .inr none => .one
  | .inr (some j) => clauseKind (q j)

def plug (q : J → Clause V) : Index V J → Port → Primary V
  | .inl (i,j) => fun
    | .left => .inl i
    | .right => .inl j
    | p => idle p
  | .inr none => idle
  | .inr (some j) => insertion (q j)

end BoundaryDomains.Template
