import Statement.Inverse.EffectiveProgram.NumberedProgram

/-! # Numbered short equations over the computed set of auxiliary wires -/

namespace BoundaryDomains.CodeGraph

open Short Compiler

structure Rows where
  wire : Type
  names : ℕ
  index : wire ≃ Fin names
  count : ℕ
  table : Fin count → Row wire

def describe {V J : Type} [Fintype V] [Fintype J] [Encodable V] [Encodable J]
    [IndexOrder J] (S : J → Network V) (c : ∀ j, Encodable (S j).Aux) : Rows :=
  ⟨V ⊕ Bundle S, _, wireIndex S c, (gateArray S).length, tableOf S⟩

def Input.shorten (A : Input) : Rows := by
  letI := byCode A.J
  letI := Encodable.decidableEqOfEncodable A.V
  exact describe (circuits A.expr) (fun j => rowCircuitCode (A.expr j))

end BoundaryDomains.CodeGraph
