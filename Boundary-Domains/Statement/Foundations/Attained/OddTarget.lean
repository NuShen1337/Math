import Statement.Foundations.EffectiveGraphs.GraphEdge
import Statement.Foundations.Alternation.GameTable
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Powerset

/-! # Finite-dimensional non-oracular homomorphism instances -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def gameGraph (X Y : Graph) : Graph :=
  ⟨X.n * Y.n, (game X.G Y.G).comap finProdFinEquiv.symm⟩

def maps (Y X : Graph) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ P : Table (Fin X.n × Fin Y.n) d, QuantumMap .complex X.G Y.G P

def fiveCycle : Graph := ⟨5,SimpleGraph.cycleGraph 5⟩

abbrev PairsOfFive := ↥((Finset.univ : Finset (Fin 5)).powersetCard 2)

def disjointPairs : SimpleGraph PairsOfFive where
  Adj x y := Disjoint x.val y.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro x h
    have hc := (Finset.mem_powersetCard.mp x.property).2
    rw [disjoint_self.mp h] at hc
    simp at hc

def oddThree : Graph :=
  ⟨Fintype.card PairsOfFive,labelGraph disjointPairs⟩

end BoundaryDomains.Attained
