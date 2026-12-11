import Paper.ComponentGridValue

namespace NPOracle.ComponentGrid.Memo

variable {I : Type} {a : Point I}

abbrev Cell (a : Point I) := ∀ i, Fin (a i + 1)

def point (x : Cell a) : Point I := fun i => (x i).val

def last (a : Point I) : Cell a := fun i => Fin.last (a i)

variable [DecidableEq I]

def prev (x : Cell a) (i : I) : Cell a :=
  Function.update x i ⟨(x i).val - 1,by have := (x i).isLt; omega⟩

variable [Fintype I]

def level (x : Cell a) := ∑ i, (x i).val

def order (xs : List (Cell a)) :=
  xs.mergeSort (fun x y => decide (level y ≤ level x))

def inputs (x : Cell a) := Finset.univ.filter fun i => 0 < (x i).val

structure State (a : Point I) where
  table : Cell a → Nat
  writes : Nat
  reads : Nat

/-- One table read per incoming edge, one write at the current vertex.
The schedule is in descending order and processed from the right. -/
def visit (g : (I → Bool) → Bool) (x : Cell a) (s : State a) : State a :=
  let v := (inputs x).sup fun i =>
    s.table (prev x i) + bitChange (parity g (point (prev x i))) (parity g (point x))
  ⟨Function.update s.table x v, s.writes + 1, s.reads + (inputs x).card⟩

def fill (g : (I → Bool) → Bool) (xs : List (Cell a)) : State a :=
  xs.foldr (visit g) ⟨fun _ => 0,0,0⟩

noncomputable def schedule (a : Point I) := order (Finset.univ : Finset (Cell a)).toList

noncomputable def solve (g : (I → Bool) → Bool) (a : Point I) := fill g (schedule a)

end NPOracle.ComponentGrid.Memo
