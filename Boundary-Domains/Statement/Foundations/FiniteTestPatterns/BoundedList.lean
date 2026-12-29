import Statement.Foundations.FiniteTestPatterns.ChosenInput
import Statement.Foundations.FiniteDecision.InversionData

/-! # A finite list of equation names and explicit variable positions -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

structure BoundedList (I W : Type) where
  count : ℕ
  vars : ℕ
  positive : 0 < count
  kind : Fin count → Option I
  wire : Fin count → W → Fin vars
  covers : ∀ v, ∃ j w, wire j w = v

def BoundedList.rows (p : BoundedList I W) :
    Stencil (Fin p.vars) (Fin p.count) W :=
  ⟨⟨0,p.positive⟩,p.wire,p.covers⟩

def BoundedList.apply (p : BoundedList I W) (L : I → Expr W) :
    Fin p.count → Expr (Fin p.vars) :=
  requested p.rows L p.kind

def BoundedList.atRow (p : BoundedList I W) (i : ℕ) : Fin p.count :=
  ⟨i % p.count,Nat.mod_lt _ p.positive⟩

end BoundaryDomains.Bounded
