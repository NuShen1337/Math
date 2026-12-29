import Statement.Foundations.Reader.JointData
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Binary questions and their conflict graph -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}

structure Questions (C V : Type) where
  width : C → ℕ
  name : ∀ c, Fin (width c) → V
  distinct : ∀ c, Function.Injective (name c)
  accepts : ∀ c, (Fin (width c) → Bool) → Bool

abbrev Questions.Answers (D : Questions C V) (c : C) :=
  {a : Fin (D.width c) → Bool // D.accepts c a = true}

abbrev Questions.Vertex (D : Questions C V) := Σ c, D.Answers c

def Questions.graph (D : Questions C V) : SimpleGraph D.Vertex where
  Adj u v := (u ≠ v ∧ u.1 = v.1) ∨ ∃ i j,
    D.name u.1 i = D.name v.1 j ∧ u.2.val i ≠ v.2.val j
  symm := by
    constructor
    intro u v h
    rcases h with ⟨hu,hv⟩|⟨i,j,he,hn⟩
    · exact Or.inl ⟨hu.symm,hv.symm⟩
    · exact Or.inr ⟨j,i,he.symm,hn.symm⟩
  loopless := by
    constructor
    intro u h
    rcases h with ⟨he,_⟩|⟨i,j,he,hn⟩
    · exact he rfl
    · exact hn (congrArg u.2.val (D.distinct _ he))

def Questions.row (D : Questions C V) (T : Table D.Vertex d) (c : C) : Table (D.Answers c) d :=
  fun a => T ⟨c,a⟩

def Questions.eventAt (D : Questions C V) (T : Table D.Vertex d) (c : C)
    (i : Fin (D.width c)) (s : Bool) : Square d :=
  ∑ a : D.Answers c, if a.val i = s then D.row T c a else 0

def Questions.observable (D : Questions C V) (T : Table D.Vertex d) (c : C)
    (i : Fin (D.width c)) : Square d :=
  D.eventAt T c i false - D.eventAt T c i true

end BoundaryDomains.Binary
