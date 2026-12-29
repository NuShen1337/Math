import Statement.Inverse.EffectiveOrder.EncodeAux
import Statement.Inverse.Paths.PathData
import Statement.Inverse.Shortening.EightData

/-! # From a computed list of gates to a numbered table -/

namespace BoundaryDomains.Short

variable {V J : Type}

def gateRecord (g : Gate V) : Compiler.Row V where
  terms := g.letters.length
  positive := by cases g <;> simp [Gate.letters]
  word := g.letters.get
  active := by
    intro i
    cases g <;> simp only [Gate.letters, List.length_cons, List.length_nil] at i <;>
      fin_cases i <;> exact Nat.zero_lt_succ _
  budget := by
    have h := List.map_ofFn (f := g.letters.get) (g := List.length)
    rw [List.ofFn_get] at h
    rw [← List.sum_ofFn]
    change (List.ofFn (List.length ∘ g.letters.get)).sum ≤ 8
    rw [← h]
    cases g <;> simp [Gate.letters]

variable [Fintype J] [IndexOrder J]

def gateArray (S : J → Network V) : List (Gate (V ⊕ Bundle S)) :=
  if Fintype.card J = 0 then [.root blank] else aggregate S

def tableOf (S : J → Network V) (j : Fin (gateArray S).length) :=
  gateRecord ((gateArray S).get j)

def circuits [DecidableEq V] (f : J → Program.Expr V) (j : J) := rowCircuit (f j)

end BoundaryDomains.Short
