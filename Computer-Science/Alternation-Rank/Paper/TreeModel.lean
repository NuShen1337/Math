import Paper.FlipCountModel
import Mathlib.Logic.Relation

namespace NPOracle

namespace SignedTree

variable {n : Nat}

def Edge (G : SignedDAG n) (a b : Fin n) : Prop :=
  ∃ h : a.val < b.val, G.pos b ⟨a.val, h⟩ ∨ G.neg b ⟨a.val, h⟩

def NegativeEdge (G : SignedDAG n) (a b : Fin n) : Prop :=
  ∃ h : a.val < b.val, G.neg b ⟨a.val, h⟩

abbrev Reaches (G : SignedDAG n) := Relation.ReflTransGen (Edge G)

/-- A forest oriented toward its roots. A graph with a specified output root
is an in-tree when all vertices reach that root. -/
structure SingleSignedForest (G : SignedDAG n) : Prop where
  uniqueNext : Relator.RightUnique (Edge G)
  singleSign : ∀ i j, G.pos i j → ¬ G.neg i j

noncomputable def negativeSources (G : SignedDAG n) (root : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ w, NegativeEdge G v w ∧ Reaches G w root

def ancestorGraph (G : SignedDAG n) (root : Fin n) : SignedDAG n where
  pos i j := Reaches G i root ∧ G.pos i j
  neg i j := Reaches G i root ∧ G.neg i j

noncomputable def negativeEdges (G : SignedDAG n) (root : Fin n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => NegativeEdge G e.1 e.2 ∧ Reaches G e.2 root

end SignedTree

end NPOracle
