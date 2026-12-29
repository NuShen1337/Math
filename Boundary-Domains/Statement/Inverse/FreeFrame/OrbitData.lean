import Statement.Inverse.Shortening.ChainData
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Signed word actions on a single vector -/

noncomputable section
namespace BoundaryDomains.Orbit

open Module Short
open scoped InnerProductSpace Classical

variable {V I : Type} {l : ℕ}
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

abbrev Operators (V : Type) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  V → E ≃ₗᵢ[ℂ] E

abbrev Poly (V : Type) := List (ℂ × Wrd V)

abbrev Index (V : Type) (l : ℕ) := Σ a : Fin (l+1), Fin a.val → Letter V

def step (U : Operators V E) (a : Letter V) : E ≃ₗᵢ[ℂ] E :=
  if a.2 then (U a.1).symm else U a.1

def applyWord (U : Operators V E) (x : E) : Wrd V → E
  | [] => x
  | a :: w => step U a (applyWord U x w)

def evaluate (U : Operators V E) (x : E) (p : Poly V) : E :=
  (p.map (fun t => t.1 • applyWord U x t.2)).sum

def vector (U : Operators V E) (x : E) (i : Index V l) : E :=
  applyWord U x (List.ofFn i.2)

def space (U : Operators V E) (x : E) (l : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (vector (l := l) U x))

end BoundaryDomains.Orbit
