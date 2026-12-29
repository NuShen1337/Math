import Statement.Inverse.EffectiveOrder.CodedOrder

/-! # Finite inputs to the labelled graph construction -/

namespace BoundaryDomains.CodeGraph

open Program

structure Input where
  V : Type
  J : Type
  finiteV : Fintype V
  finiteJ : Fintype J
  codeV : Encodable V
  codeJ : Encodable J
  expr : J → Expr V

attribute [instance] Input.finiteV Input.finiteJ Input.codeV Input.codeJ

def fromExpr {V J : Type} [Fintype V] [Fintype J] [Encodable V] [Encodable J]
    (f : J → Expr V) : Input :=
  ⟨V,J,inferInstance,inferInstance,inferInstance,inferInstance,f⟩

end BoundaryDomains.CodeGraph
