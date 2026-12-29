import Statement.Inverse.Compiler.AxisData
import Statement.Foundations.Reader.ReaderGraph

/-! # Placing one reader on a specified ordered pair -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

structure AxisPair where
  src : Axis
  dst : Axis
  distinct : src ≠ dst

abbrev Extra := {s : Reader.Prompt // s ≠ .r₁}

abbrev NewAnswer := Extra × Answer

def AxisPair.rest (p : AxisPair) : Fin 9 ↪o Axis :=
  ({p.src,p.dst}ᶜ : Finset Axis).orderEmbOfFin (by
    rw [Finset.card_compl,Finset.card_pair p.distinct]
    rfl)

def AxisPair.place (p : AxisPair) : Reader.Slot → Axis
  | .inl (false,false) => p.src
  | .inl (true,false) => p.dst
  | .inl (false,true) => p.rest 0
  | .inl (true,true) => p.rest 1
  | .inr i => p.rest (Fin.natAdd 2 i)

def combine (p : AxisPair) (X : Axis → V) (Y : NewAnswer → V) : Reader.Vertex → V
  | .inl (s,a) => if h : s = .r₁ then X (p.place (.inl a)) else Y (⟨s,h⟩,a)
  | .inr i => X (p.place (.inr i))

def fresh (T : Reader.Vertex → V) (i : NewAnswer) := T (.inl (i.1.1,i.2))

def output (Y : NewAnswer → V) (s : Bool) := Y (⟨.c₂,by decide⟩,false,s)

end BoundaryDomains.Compiler
