import Statement.Foundations.Oracle.OracleGraph

/-! # Literal occurrences of a binary-named 3-CNF formula -/

namespace BoundaryDomains.ThreeCNF

open Effective

abbrev Literal := List Bool × Bool

/-- The second component is the bit required for a literal to hold.
Every clause occupies three consecutive positions, with repetitions allowed. -/
structure Formula where
  rows : ℕ
  entry : Fin (rows*3) → Literal

def place {m : ℕ} (c : Fin m) (j : Fin 3) : Fin (m*3) :=
  finProdFinEquiv (c,j)

def clause {m : ℕ} (i : Fin (m*3)) : Fin m :=
  (finProdFinEquiv.symm i).1

def satisfiable (p : Formula) : Prop :=
  ∃ a : List Bool → Bool, ∀ c : Fin p.rows, ∃ j : Fin 3,
    a (p.entry (place c j)).1 = (p.entry (place c j)).2

def edgeBit (p : Formula) (i j : Fin (p.rows*3)) : Bool :=
  decide (i ≠ j ∧ (i.val / 3 = j.val / 3 ∨
    (p.entry i).1 = (p.entry j).1 ∧ (p.entry i).2 ≠ (p.entry j).2))

def graph (p : Formula) : Graph where
  n := p.rows*3
  G :=
    { Adj i j := edgeBit p i j = true
      symm := ⟨by
        intro i j h
        simp only [edgeBit,decide_eq_true_eq] at h ⊢
        exact ⟨Ne.symm h.1,h.2.imp Eq.symm (fun e => ⟨e.1.symm,Ne.symm e.2⟩)⟩⟩
      loopless := ⟨by intro i h; simp [edgeBit] at h⟩ }

end BoundaryDomains.ThreeCNF
