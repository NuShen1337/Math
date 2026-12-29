import Theoretical.Inverse.ArenaTransfer.ContestIndices
import Theoretical.Foundations.GameCoding.ComputablePairs

/-! # Running the decoder on each pair of numerical labels -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

variable {A : Type} [Alphabet A] {e u v : A → ℕ}

theorem owner_run (h : PrintedGames H) (he : Run Zero e) (hu : Run Zero u) :
    Run Zero (fun a => (expandContest (H.arena (e a))).ownerAt (u a)) := by
  have hn := h.answers.comp he
  have hsize := (h.questions.comp he).nmul hn
  exact ((hu.nlt hsize).ite (hu.ndiv hn) (Run.const 0)).ext fun a =>
    (expanded_owner _ _).symm

theorem cross_run (h : PrintedGames H) (he : Run Zero e) (hu : Run Zero u) (hv : Run Zero v) :
    Computes Zero (fun a => ∃ p ∈ (expandContest (H.arena (e a))).game.cross,
      p.1.val = u a ∧ p.2.val = v a) := by
  have hn := h.answers.comp he
  have hsize := (h.questions.comp he).nmul hn
  have hdiff := ((hu.ndiv hn).neqNat (hv.ndiv hn)).not
  have hbad := h.rejection he (hu.ndiv hn) (hv.ndiv hn) (hu.nmod hn) (hv.nmod hn)
  exact ((hu.nlt hsize).and ((hv.nlt hsize).and (hdiff.and hbad))).ext fun a =>
    (listed_cross H _ _ _).symm

end BoundaryDomains.Controller
