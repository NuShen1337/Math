import Statement.ProjectiveRank

/-! The fifteen-axis reader. Only the incidences enter the graph. -/

noncomputable section
namespace Fifteen

abbrev Axis := Fin 15
abbrev Answer := Bool × Bool
abbrev Seat := Answer ⊕ Fin 11
abbrev Extra := Fin 5
abbrev Prompt := Option Extra

/-- A set bit denotes a minus sign. Only the last column has odd parity. -/
def bit (p : Prompt) (k : Fin 3) (a : Answer) : Bool :=
  match k with
  | 0 => a.1
  | 1 => a.2
  | 2 => (a.1 ^^ a.2) ^^ decide (p = some 4)

def row : Fin 3 → Prompt
  | 0 => none
  | 1 => some 0
  | 2 => some 1

def col : Fin 3 → Prompt
  | 0 => some 2
  | 1 => some 3
  | 2 => some 4

structure Site where
  i : Axis
  j : Axis
  ne : i ≠ j

def Site.flip (s : Site) : Site := ⟨s.j,s.i,s.ne.symm⟩

namespace Site
variable (s : Site)

def rest := (Finset.univ.erase s.i).erase s.j

theorem card_rest : s.rest.card = 13 := by
  have hj : s.j ∈ Finset.univ.erase s.i := Finset.mem_erase.mpr ⟨s.ne.symm, Finset.mem_univ _⟩
  rw [rest, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ _)]
  rfl

def slot : Seat → (Bool ⊕ Fin 13)
  | .inl (b,false) => .inl b
  | .inl (false,true) => .inr 0
  | .inl (true,true) => .inr 1
  | .inr k => .inr ⟨k.val+2, by omega⟩

def place : Bool ⊕ Fin 13 → Axis
  | .inl false => s.i
  | .inl true => s.j
  | .inr k => s.rest.orderEmbOfFin s.card_rest k

theorem place_injective : Function.Injective s.place := by
  have hm (k : Fin 13) : s.place (.inr k) ≠ s.i ∧ s.place (.inr k) ≠ s.j := by
    have ht := s.rest.orderEmbOfFin_mem s.card_rest k
    have hq := Finset.mem_erase.mp ht
    exact ⟨(Finset.mem_erase.mp hq.2).1, hq.1⟩
  rintro (b|k) (c|l) h
  · cases b <;> cases c
    · rfl
    · exact (s.ne h).elim
    · exact (s.ne h.symm).elim
    · rfl
  · cases b
    · exact ((hm l).1 h.symm).elim
    · exact ((hm l).2 h.symm).elim
  · cases c
    · exact ((hm k).1 h).elim
    · exact ((hm k).2 h).elim
  · exact congrArg Sum.inr ((s.rest.orderEmbOfFin s.card_rest).injective h)

/-- The first two unused axes, in increasing order, finish the active block. -/
def layout : Seat ≃ Axis :=
  Equiv.ofBijective (s.place ∘ slot) (by
    rw [Fintype.bijective_iff_injective_and_card]
    have hs : ∀ a b, slot a = slot b → a = b := by decide
    exact ⟨s.place_injective.comp (fun {a b} => hs a b), by decide⟩)

@[simp] theorem left : s.layout (.inl (false,false)) = s.i := rfl
@[simp] theorem right : s.layout (.inl (true,false)) = s.j := rfl

end Site

/-- One family of readers sharing the same frame. -/
abbrev Deck (R : Type) := Axis ⊕ R × Extra × Answer
/-- The first summand records the frame once. Each additional panel supplies
fifteen occurrences, eleven of which point to existing axes. -/
abbrev Ticket (R : Type) := Axis ⊕ R × Extra × Seat

variable {R : Type} (S : R → Site)

def seat (r : R) (p : Prompt) : Seat → Deck R
  | .inl a => match p with
    | none => .inl ((S r).layout (.inl a))
    | some k => .inr (r,k,a)
  | .inr l => .inl ((S r).layout (.inr l))

def owner : Ticket R → Deck R
  | .inl i => .inl i
  | .inr (r,k,u) => seat S r (some k) u

/-- Output `false` is positive and `true` is negative. -/
def output (r : R) (b : Bool) : Deck R := .inr (r,3,false,b)

inductive DeckEdge : Deck R → Deck R → Prop
  | axis (i j : Axis) (h : i ≠ j) : DeckEdge (.inl i) (.inl j)
  | panel (r : R) (k : Extra) (u v : Seat) (h : u ≠ v) :
      DeckEdge (seat S r (some k) u) (seat S r (some k) v)
  | cross (r : R) (i j : Fin 3) (a b : Answer)
      (h : bit (row i) j a ≠ bit (col j) i b) :
      DeckEdge (seat S r (row i) (.inl a)) (seat S r (col j) (.inl b))

end Fifteen
end
