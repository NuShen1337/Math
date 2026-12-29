import Statement.Foundations.FiniteDecision.InversionData
import Statement.Foundations.FiniteTest.SyntaxLength

/-! # Prefix encoding of real feasibility over a binary alphabet -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def binary (n : ℕ) : List Bool :=
  fieldCode (List.ofFn fun i : Fin n.size => n.testBit i.val)

def ratCode (q : ℚ) : List Bool :=
  binary q.num.toNat ++ binary (-q.num).toNat ++ binary q.den

def keyCode : Key → List Bool
  | (k,a,b,i,j,c) =>
    unitCode k ++ unitCode a ++ unitCode b ++ unitCode i ++ unitCode j ++ unitCode c

def expressionCode : Term → List Bool
  | .coord i => [false,false] ++ keyCode i
  | .const q => [false,true] ++ ratCode q
  | .plus a b => [true,false] ++ expressionCode a ++ expressionCode b
  | .times a b => [true,true] ++ expressionCode a ++ expressionCode b

def literalSize (q : ℚ) := (ratCode q).length

def fixedFormula (real : Bool) (T : Graph) :=
  formula real T (if real then 22 else 11) 0 ((T.n:ℚ)/11)

end BoundaryDomains.FiniteTest
