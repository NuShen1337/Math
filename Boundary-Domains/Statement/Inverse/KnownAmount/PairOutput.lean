import Statement.Inverse.EffectiveProgram.DegreeOutput
import Statement.Inverse.NumberedMinimum.ClippingPrinter
import Statement.Foundations.Experiments.JoinData

/-! # The graph and integer for a pair of complementary gaps -/

namespace BoundaryDomains.CodeGraph

open Counter Program SimpleGraph

def paidUnion (A B : Diagram) (m : ℕ) :
    SimpleGraph ((Fin A.n ⊕ Fin B.n) ⊕ Fin m) :=
  graphJoin (A.G ⊕g B.G) (⊥ : SimpleGraph (Fin m))

instance paidUnionRel (A B : Diagram) (m : ℕ) : DecidableRel (paidUnion A B m).Adj := by
  letI := sumRel A.G B.G
  letI := sumRel (A.G ⊕g B.G)ᶜ (⊥ : SimpleGraph (Fin m))ᶜ
  unfold paidUnion graphJoin
  infer_instance

def paidNumber (A B : Diagram) (m : ℕ) :
    ((Fin A.n ⊕ Fin B.n) ⊕ Fin m) ≃ Fin (A.n+B.n+m) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def Diagram.onBranch (A B : Diagram) (m : ℕ) :=
  encodeGraph (paidUnion A B m) (paidNumber A B m)

def Input.pairOutput (A : Input) (r : ℕ) : Diagram × ℕ :=
  let B := (fromExpr (ones 4)).arithmetic
  let m := B.quota + A.limiting.quota - 4
  let Z := (B.diagram.onBranch A.limiting.diagram m).cubic r
  (Z.1,m+Z.2)

def pairGraph (P : Template) (e r : ℕ) : Diagram × ℕ :=
  (tape (P.atIndex e) false).pairOutput r

end BoundaryDomains.CodeGraph
