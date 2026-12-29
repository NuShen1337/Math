import Statement.Foundations.GameCoding.LiteratureGames
import Theoretical.Foundations.SourcePrograms.ProgramSpecialization
import Theoretical.Foundations.GameAlgorithms.SamplerCounting
import Theoretical.Foundations.TwoPlayers.StateNormalization

/-! # The halting theorem in the vector-loss convention -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical Matrix

variable {m n : ℕ} {H : Games}

theorem MIPHalting.vector_games (h : MIPHalting) {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ H : Games, GameAlgorithm H ∧ ∀ e,
    ((f e).Dom → ∃ d, ∃ M N : Strategy (H.questions e) (H.answers e) d,
      Measurement M ∧ Measurement N ∧ ∃ R : Square d, R ≠ 0 ∧
        (∀ x a, M x a * R = R * (M x a)ᵀ) ∧
        (∀ x a, N x a * R = R * (N x a)ᵀ) ∧ (H.arena e).vectorLoss M N R = 0) ∧
    (¬(f e).Dom → ∀ d, ∀ M N : Strategy (H.questions e) (H.answers e) d,
      Measurement M → Measurement N →
        ∀ R : Square d, R ≠ 0 → 1/2 ≤ (H.arena e).vectorLoss M N R) := by
  obtain ⟨H,hr,hs,hh⟩ := h
  obtain ⟨b,hb,he⟩ := specialize_blank hf
  refine ⟨H.reindex b,(sampled_algorithm hr hs).reindex hb,fun e => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨d,M,N,hm,hn,T,hu,hc,hd,hw⟩ := (hh (b e)).1 ((he e).mpr hy)
    obtain ⟨ht,hl⟩ := perfect_vector hm hn hu hw
    exact ⟨d,M,N,hm,hn,T,ht,hc.matrix,hd.matrix,hl⟩
  · intro hn d M N hm ha R hR
    exact sound_vector hm ha ((hh (b e)).2 (mt (he e).mp hn) d M N hm ha) hR

end BoundaryDomains.Effective
