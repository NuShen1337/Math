import Paper.Score
import Mathlib.Logic.Equiv.Defs

namespace NPOracle.Ancestor

variable {n m : Nat}

def induced (G : SignedDAG n) (A : Transcript n) : SignedDAG n where
  pos i j := A i = true ∧ G.pos i j
  neg i j := A i = true ∧ G.neg i j

noncomputable def cost (G : SignedDAG n) (A : Transcript n) :=
  total fun i => indicator (A i = true) (pathWeight (induced G A) i)

abbrev Kept (A : Transcript n) := { i // A i = true }

def Pos (G : SignedDAG n) (i j : Fin n) := ∃ h : i.val < j.val, G.pos j ⟨i.val,h⟩
def Neg (G : SignedDAG n) (i j : Fin n) := ∃ h : i.val < j.val, G.neg j ⟨i.val,h⟩

def Closed (G : SignedDAG n) (A : Transcript n) :=
  ∀ i j, A j = true → Pos G i j ∨ Neg G i j → A i = true

structure Matches (G : SignedDAG n) (H : SignedDAG m) (A : Transcript n) (B : Transcript m)
    (e : Kept A ≃ Kept B) : Prop where
  left : Closed G A
  right : Closed H B
  pos : ∀ i j : Kept A, Pos G i.val j.val ↔ Pos H (e i).val (e j).val
  neg : ∀ i j : Kept A, Neg G i.val j.val ↔ Neg H (e i).val (e j).val

end NPOracle.Ancestor
