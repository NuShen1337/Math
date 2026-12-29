import Statement.Foundations.Alternation.FoldData

/-! # Rows, columns and admissible signs of the magic square -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

abbrev Context := Fin 3 ⊕ Fin 3

abbrev Answer := Bool × Bool

abbrev Vertex := Context × Answer

def lastColumn : Context := .inr 2

def oddLine (c : Context) : Bool := decide (c = lastColumn)

def cell (c : Context) (k : Fin 3) : Fin 3 × Fin 3 :=
  Sum.elim (fun i => (i,k)) (fun j => (k,j)) c

/-- A true bit denotes a minus sign. The first two bits fix the third. -/
def signs (c : Context) (a : Answer) : Fin 3 → Bool :=
  ![a.1, a.2, (a.1 ^^ a.2) ^^ oddLine c]

def spin (b : Bool) : ℤ := if b then -1 else 1

def graph : SimpleGraph Vertex where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ ∃ i j,
    cell u.1 i = cell v.1 j ∧ signs u.1 u.2 i ≠ signs v.1 v.2 j)
  symm := by
    constructor
    rintro u v ⟨h,e|⟨i,j,he,hn⟩⟩
    · exact ⟨h.symm,Or.inl e.symm⟩
    · exact ⟨h.symm,Or.inr ⟨j,i,he.symm,hn.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def rowIndex : Context ≃ Fin 6 := Fintype.equivFinOfCardEq (by simp [Context])

def forgetAnswers : graphᶜ →g (⊥ : SimpleGraph Context)ᶜ where
  toFun := Prod.fst
  map_rel' := by
    intro u v h
    obtain ⟨hd,he⟩ := (graph.compl_adj u v).mp h
    exact ((⊥ : SimpleGraph Context).compl_adj _ _).mpr ⟨fun e => he ⟨hd,Or.inl e⟩, by simp⟩

end BoundaryDomains.Magic
