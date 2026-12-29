import Statement.Inverse.Cubic.ThreadGraph

/-! # One socket at each missing incidence and one bridge at each socket -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V]

abbrev Socket (G : SimpleGraph V) := Σ v : V, Fin (3-G.degree v)

abbrev Completion (G : SimpleGraph V) (W : Type) := V ⊕ (Socket G × W)

def joinPorts (G : SimpleGraph V) (J : SimpleGraph W) (p : W) :
    SimpleGraph (Completion G W) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr b => b.1.1 = a ∧ b.2 = p
    | .inr a, .inl b => a.1.1 = b ∧ a.2 = p
    | .inr a, .inr b => (layers (Socket G) J).Adj a b
  symm.symm := by
    rintro (a|a) (b|b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl := by
    rintro (a|a) h
    · exact h.ne rfl
    · exact h.ne rfl

end BoundaryDomains.Cubic
