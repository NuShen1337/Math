import Statement.Foundations.GameCoding.LiteratureGames
import Statement.Foundations.GameCoding.GamePrinting
import Theoretical.Foundations.GamePerfect.PerfectEvents

/-! # The halting input follows from the bipartite game guarantees -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

open Matrix
open scoped Matrix

theorem halting_from_vector_games (H : Games) (hp : PrintedGames H)
    (hs : ∀ e, separate (H.arena e))
    (hy : ∀ e, Halt e → ∃ d, ∃ M : Strategy (H.questions e) (H.answers e) d,
      Measurement M ∧ ∃ R : Square d, R ≠ 0 ∧
        (∀ x a, M x a * R = R * (M x a)ᵀ) ∧ (H.arena e).vectorLoss M M R = 0)
    (hn : ∀ e, ¬Halt e → ∀ d, ∀ M N : Strategy (H.questions e) (H.answers e) d,
      Measurement M → Measurement N →
        ∀ R : Square d, R ≠ 0 → 1/2 ≤ (H.arena e).vectorLoss M N R) :
    PrintedGames H ∧ ∀ e, separate (H.arena e) ∧
      (Halt e → (H.arena e).perfect) ∧ (¬Halt e → (H.arena e).sound (1/2)) := by
  refine ⟨hp,fun e => ⟨hs e,?_,fun h => Arena.sound_of_vectors _ (hn e h)⟩⟩
  intro h
  obtain ⟨d,M,hM,R,hR,hc,hl⟩ := hy e h
  exact Arena.perfect_of_consistent hM hR hc hl

end BoundaryDomains.Effective
