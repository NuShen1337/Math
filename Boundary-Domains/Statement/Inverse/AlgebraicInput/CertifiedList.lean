import Statement.Inverse.AlgebraicInput.IsolatingCodes

/-! # Printing the scalar list without classical enumeration -/

namespace BoundaryDomains.Isolator

open Program CodeGraph

def center (c : Test) : Expr SharedVar :=
  .add (.const c.l) (.mul (.const (c.h - c.l)) (defectExpr (.var (.inr false))))

def rationalPlug (q : Coefs) (e : Expr SharedVar) : Expr SharedVar :=
  .mul (.const (scale q)⁻¹)
    (listSum (List.ofFn (fun i : Fin q.1 => .mul (.const (q.2 i)) (power e i.val))))

def rows (c : Test) : SharedRow → Expr SharedVar
  | .inl i => siteTest i
  | .inr (.inl _) => difference (rationalPlug c.q (center c)) (defectExpr (.var (.inr true)))
  | .inr (.inr _) => difference (listSum (List.ofFn siteTest)) (center c)

def printTest (c : Test) : Input := fromExpr (divide (withUnits (rows c) c.k) c.m)

def scalar : Option Test → Input
  | none => fromExpr (fun _ : Unit => (Expr.const 0 : Expr Unit))
  | some c => printTest c

def multiple : Option Test → ℕ
  | none => 1
  | some c => c.m * 8

def program (A : Data) (h : Terminates (bracket A)) : Input :=
  scalar (search (bracket A) h)

def orderFactor (A : Data) (h : Terminates (bracket A)) : ℕ :=
  multiple (search (bracket A) h)

end BoundaryDomains.Isolator
