import Statement.Inverse.DiagramInput.GameJob
import Statement.Foundations.GameCoding.LiteratureGames

/-! # Uniform counts, owners and directed tests for a sequence of contests -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

def Contest.ownerAt (C : Contest) (i : ℕ) : ℕ :=
  if hi : i < C.labels then (C.game.owner ⟨i,hi⟩).val else 0

structure ContestData (L : ℕ → Contest) : Prop where
  labels : Run Zero (fun i => (L i).labels)
  questions : Run Zero (fun i => (L i).questions)
  owner : Run Zero (fun z : ℕ × ℕ => (L z.1).ownerAt z.2)
  cross : Computes Zero (fun z : ℕ × ℕ × ℕ =>
    ∃ a ∈ (L z.1).game.cross, a.1.val = z.2.1 ∧ a.2.val = z.2.2)

end BoundaryDomains.Controller
