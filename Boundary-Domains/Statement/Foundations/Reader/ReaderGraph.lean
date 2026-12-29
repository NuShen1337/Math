import Statement.Foundations.Reader.ReaderData

/-! # Six overlapping cliques and nine families of disagreement edges -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

inductive Prompt where
  | r₁ | r₂ | r₃ | c₁ | c₂ | c₃
  deriving DecidableEq

instance : Fintype Prompt where
  elems := {.r₁,.r₂,.r₃,.c₁,.c₂,.c₃}
  complete := by intro p; cases p <;> simp

structure Contact where
  row : Prompt
  left : Cell
  column : Prompt
  right : Cell

def contacts : List Contact :=
  [⟨.r₁,.fst,.c₁,.fst⟩, ⟨.r₁,.snd,.c₂,.fst⟩, ⟨.r₁,.pair,.c₃,.fst⟩,
   ⟨.r₂,.fst,.c₁,.snd⟩, ⟨.r₂,.snd,.c₂,.snd⟩, ⟨.r₂,.pair,.c₃,.snd⟩,
   ⟨.r₃,.fst,.c₁,.pair⟩,⟨.r₃,.snd,.c₂,.pair⟩,⟨.r₃,.pair,.c₃,.odd⟩]

abbrev Slot := Answer ⊕ Fin 7

abbrev Vertex := (Prompt × Answer) ⊕ Fin 7

def block (p : Prompt) : Slot → Vertex
  | .inl a => .inl (p,a)
  | .inr i => .inr i

def edge (x y : Vertex) : Prop :=
  (∃ p i j, i ≠ j ∧ x = block p i ∧ y = block p j) ∨
    ∃ k ∈ contacts, ∃ s t u, x = .inl (k.row,position k.left s t) ∧
      y = .inl (k.column,position k.right (!s) u)

def Grid.answers (g : Grid d) : Prompt → Question d
  | .r₁ => g.r₁
  | .r₂ => g.r₂
  | .r₃ => g.r₃
  | .c₁ => g.c₁
  | .c₂ => g.c₂
  | .c₃ => g.c₃

def loadGrid (T : Table Vertex d) : Grid d where
  r₁ a := T (.inl (.r₁,a))
  r₂ a := T (.inl (.r₂,a))
  r₃ a := T (.inl (.r₃,a))
  c₁ a := T (.inl (.c₁,a))
  c₂ a := T (.inl (.c₂,a))
  c₃ a := T (.inl (.c₃,a))

def extend (g : Grid d) (Y : Table (Fin 7) d) : Table Vertex d
  | .inl (p,a) => g.answers p a
  | .inr i => Y i

def filler (T : Table Vertex d) (i : Fin 7) := T (.inr i)

def corner (Y : Table (Fin 7) d) := 1 - ∑ i, Y i

end BoundaryDomains.Reader
