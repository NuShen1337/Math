import Paper.ComponentModel
import Mathlib.Logic.Equiv.Defs

namespace NPOracle

/-- A numbering of the vertices of a disjoint union, preserving the local
query order in each component. Components can be interleaved in this order. -/
structure ComponentLayout (I : Type) (n : I → Nat) (N : Nat) where
  place : (Σ i : I, Fin (n i)) ≃ Fin N
  earlier : ∀ i (j k : Fin (n i)), j < k → place ⟨i, j⟩ < place ⟨i, k⟩

namespace ComponentLayout

variable {I : Type} {n : I → Nat} {N : Nat}

def argument (L : ComponentLayout I n N) (i : I) (j : Fin (n i)) (p : Fin j.val) :
    Fin (L.place ⟨i, j⟩).val :=
  ⟨(L.place ⟨i, ⟨p.val, Nat.lt_trans p.isLt j.isLt⟩⟩).val, L.earlier i _ j p.isLt⟩

def edge (L : ComponentLayout I n N)
    (signed : ∀ i (j : Fin (n i)), Fin j.val → Prop) (j : Fin N) (p : Fin j.val) : Prop :=
  let v := L.place.symm j
  ∃ u : Fin v.2.val, (L.argument v.1 v.2 u).val = p.val ∧ signed v.1 v.2 u

def graph (L : ComponentLayout I n N) (G : ∀ i, SignedDAG (n i)) : SignedDAG N where
  pos := L.edge (fun i => (G i).pos)
  neg := L.edge (fun i => (G i).neg)

def project (L : ComponentLayout I n N) (x : Transcript N) (i : I) : Transcript (n i) :=
  fun j => x (L.place ⟨i, j⟩)

def assemble (L : ComponentLayout I n N) (x : ∀ i, Transcript (n i)) : Transcript N :=
  fun j => x (L.place.symm j).1 (L.place.symm j).2

def output (L : ComponentLayout I n N) (vertex : ∀ i, Fin (n i))
    (g : (I → Bool) → Bool) (x : Transcript N) : Bool :=
  g (fun i => L.project x i (vertex i))

end ComponentLayout

end NPOracle
