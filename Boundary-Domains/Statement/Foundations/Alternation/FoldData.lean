import Statement.Foundations.Experiments.Model
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Tables and quantum independent sets under maps of complement graphs -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

def fiber [Fintype V] (f : V → W) (i : W) : Finset V := univ.filter fun v => f v = i

def foldTable [Fintype V] (f : V → W) (P : Table V d) : Table W d :=
  fun i => ∑ v ∈ fiber f i, P v

structure Measurements [Fintype V] (F : Coeff) (G : SimpleGraph V)
    (P : Fin t → Table V d) : Prop where
  proj : ∀ s v, IsProjection (P s v)
  coeff : ∀ s v i j, F.admits (P s v i j)
  row : ∀ s, ∑ v, P s v = 1
  disjoint : ∀ s u v, u ≠ v → P s u * P s v = 0
  cross : ∀ s s', s ≠ s' → ∀ u v, u = v ∨ G.Adj u v → P s u * P s' v = 0

def quantumSizes [Fintype V] (F : Coeff) (G : SimpleGraph V) : Set ℕ :=
  {t | ∃ d : ℕ, 0 < d ∧ ∃ P : Fin t → Table V d, Measurements F G P}

def quantumNumber [Fintype V] (F : Coeff) (G : SimpleGraph V) := sSup (quantumSizes F G)

end BoundaryDomains.Flips
