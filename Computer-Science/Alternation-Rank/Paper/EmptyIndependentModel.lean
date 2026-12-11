import Statement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Prod

namespace NPOracle.EmptyIndependent

variable {n : Nat}

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def empty (m : Nat) : SignedDAG m where
  pos _ _ := False
  neg _ _ := False

def independent (H : Graph n) (s : Finset (Fin n)) : Bool :=
  decide (∀ u ∈ s, ∀ v ∈ s, H u v = false)

def origin (i : Fin (n * 2)) : Fin n := (finProdFinEquiv.symm i).1

def doubled (H : Graph n) : Graph (n * 2) :=
  fun i j => H (origin i) (origin j)

def support (x : Transcript n) : Finset (Fin n) := Finset.univ.filter fun i => x i = true

def output (H : Graph n) (x : Transcript (n * 2)) : Bool :=
  independent (doubled H) (support x) && (support x).card % 2 == 1

def copies (s : Finset (Fin n)) : Finset (Fin (n * 2)) :=
  (s ×ˢ (Finset.univ : Finset (Fin 2))).map finProdFinEquiv.toEmbedding

end NPOracle.EmptyIndependent
