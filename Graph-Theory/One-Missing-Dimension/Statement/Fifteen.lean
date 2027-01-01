import Statement.Wiring

/-! The unweighted graph is defined before any choice of matrices or ambient spaces. -/

noncomputable section
namespace Fifteen

variable {X I : Type} (P : I → Formula X)

abbrev Aux := Fin 14
abbrev Label := Deck (Main P) ⊕ (Test P × Deck Aux) ⊕ I
abbrev Stub := Ticket (Main P) ⊕ Test P × Ticket Aux

def mainNode (u : Deck (Main P)) : Label P := .inl u
def auxNode (t : Test P) (u : Deck Aux) : Label P := .inr (.inl (t,u))
def testNode (t : Test P) : Label P := auxNode P t (.inl 0)
def dataNode (i : I) : Label P := .inr (.inr i)
def signNode (i : I) : Label P := testNode P (.inr (.inr i))

inductive Edge : Label P → Label P → Prop
  | main {u v} (e : DeckEdge (wiring P) u v) : Edge (mainNode P u) (mainNode P v)
  | aux (t : Test P) {u v} (e : DeckEdge starSite u v) : Edge (auxNode P t u) (auxNode P t v)
  | link {t u} (e : Link P t u) : Edge (testNode P t) (mainNode P u)
  | off (i : I) (a) (h : a ∉ (P i).recordSupport) : Edge (dataNode P i) (mainNode P (.inl a))
  | step (i : I) (k) : Edge (dataNode P i) (mainNode P (stepOut P i k))
  | sign (i : I) : Edge (dataNode P i) (signNode P i)

theorem DeckEdge.ne {R : Type} {S : R → Site} {u v : Deck R} (h : DeckEdge S u v) : u ≠ v := by
  cases h with
  | axis i j he => exact fun e => he (Sum.inl.inj e)
  | panel r k u v he =>
    intro e
    apply he
    cases u <;> cases v <;> simp [seat] at e ⊢ <;> assumption
  | cross r i j a b he =>
    fin_cases i <;> fin_cases j <;> simp [row,col,seat]

theorem Edge.ne {P : I → Formula X} {u v} (h : Edge P u v) : u ≠ v := by
  cases h with
  | main e => exact fun h => e.ne (Sum.inl.inj h)
  | aux _ e => exact fun h => e.ne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
  | link _ | off _ _ _ | step _ _ | sign _ => simp [signNode,testNode,auxNode,mainNode,dataNode]

def stubLabel : Stub P → Label P
  | .inl u => mainNode P (owner (wiring P) u)
  | .inr (t,u) => auxNode P t (owner starSite u)

/-- One independent clone for each control occurrence and weight index.
The second summand carries the data vertices with their own multiplicities. -/
abbrev Vertex (B : ℕ) := (Stub P × Fin B) ⊕ (Σ i, Fin (15 * (P i).weight))

def label {B : ℕ} : Vertex P B → Label P
  | .inl (u,_) => stubLabel P u
  | .inr ⟨i,_⟩ => dataNode P i

def graph (B : ℕ) : SimpleGraph (Vertex P B) where
  Adj x y := Edge P (label P x) (label P y) ∨ Edge P (label P y) (label P x)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => (h.elim id id).ne rfl⟩

def weights [Fintype I] := ∑ i, (P i).weight
def panels [Fintype X] [Fintype I] :=
  1 + Fintype.card (Main P) * 5 + Fintype.card (Test P) * (1 + 14*5)
def Q [Fintype X] [Fintype I] (B : ℕ) := B * panels P + weights P

end Fifteen
end
