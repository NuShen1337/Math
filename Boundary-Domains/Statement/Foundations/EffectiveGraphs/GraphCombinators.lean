import Statement.Foundations.EffectiveGraphs.GraphEdge
import Statement.Foundations.Experiments.Definitions
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Disjoint union, join and replication with explicit labels -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

def label {V : Type} {n : ℕ} (X : SimpleGraph V) (e : V ≃ Fin n) : Graph :=
  ⟨n, X.comap e.symm⟩

def Graph.empty (n : ℕ) : Graph := ⟨n, ⊥⟩

def Graph.clique (n : ℕ) : Graph := ⟨n, ⊤⟩

def Graph.union (T U : Graph) : Graph := label (T.G ⊕g U.G) finSumFinEquiv

def Graph.join (T U : Graph) : Graph := label (graphJoin T.G U.G) finSumFinEquiv

def Graph.copies (T : Graph) (k : ℕ) : Graph :=
  label (Clip.repeatGraph T.G k) finProdFinEquiv

def Graph.complement (T : Graph) : Graph := ⟨T.n,T.Gᶜ⟩

end BoundaryDomains.Effective
