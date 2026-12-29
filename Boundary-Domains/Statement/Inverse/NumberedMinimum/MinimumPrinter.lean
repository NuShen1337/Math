import Statement.Inverse.GraphMinimum.JoinTests
import Statement.Inverse.ThresholdWriter.SafeEquation
import Statement.Inverse.EffectiveProgram.ApplyCompiler
import Statement.Inverse.EffectiveLayers.NumberedUnion

/-! # Printing the graph minimum from adjacency bits -/

namespace BoundaryDomains.CodeGraph

open Program SimpleGraph

def pairedRows (A B : Diagram) :
    Minimum.PairTest (Fin A.n × Fin B.n) → Expr ((Fin A.n × Fin B.n) × Bool)
  | .inl v => Minimum.deficit false v
  | .inr (.inl (u,v)) =>
      if A.G.Adj v.1 u.1 ∨ (v.1 = u.1 ∧ v.2 ≠ u.2) then
        .mul (Minimum.multiplier false v) (Minimum.multiplier false u)
      else .const 0
  | .inr (.inr (u,v)) =>
      if B.G.Adj v.2 u.2 ∨ (v.2 = u.2 ∧ v.1 ≠ u.1) then
        .mul (Minimum.multiplier true v) (Minimum.multiplier true u)
      else .const 0

def pairInput (A B : Diagram) : Input := fromExpr (pairedRows A B)

def Input.reserveRows (A : Input) : Input := { A with expr := Minimum.reserved A.expr }

def Diagram.addPoints (A : Diagram) (n : ℕ) : Diagram :=
  letI := sumRel A.G (⊥ : SimpleGraph (Fin n))
  encodeGraph (A.G ⊕g (⊥ : SimpleGraph (Fin n))) finSumFinEquiv

def Diagram.lowerOf (A B : Diagram) : Diagram × ℕ :=
  let L := (pairInput A B).reserveRows
  (L.diagram.addPoints (A.n * B.n), L.quota)

end BoundaryDomains.CodeGraph
