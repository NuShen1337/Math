import Statement.Foundations.Saturation.ArenaGraph
import Statement.Foundations.EffectiveGraphs.GraphEdge
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite labels encoded by digits in the base given by the clique count -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

def colour (m k i : ℕ) : ℕ := k / m^i % m

def assignment (T : Graph) (m k : ℕ) : Prop :=
  (∀ a < m, ∃ i < T.n, colour m k i = a) ∧
  ∀ i < T.n, ∀ j < T.n, i ≠ j → colour m k i = colour m k j → T.edge i j

end BoundaryDomains.Effective
