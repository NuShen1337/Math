import Theoretical.Foundations.GameAlgorithms.GameConversion
import Theoretical.Foundations.GameAlgorithms.FinitePrefixSearch
import Theoretical.Foundations.TaggedGames.SuperBranches
import Theoretical.Foundations.TaggedGames.CompressionStages
import Theoretical.Foundations.GamePerfect.TracialLoss

/-! # The prefix tests give the full true and false branches for the same printed game -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem MNYCompression.games (h : MNYCompression) (r : ℕ × ℕ × ℕ → Prop) (hr : Computes Zero r) :
    ∃ H : Games, PrintedGames H ∧ ∀ e,
      ((∀ i, ∃ j, r (e,i,j)) → tailStep (H.arena e)) ∧
      ((∃ i, ∀ j, ¬r (e,i,j)) → ∃ ε, 0 < ε ∧ (H.arena e).sound ε) ∧
      (∀ d, 0 < d → ∀ M : Strategy (H.questions e) (H.answers e) d, Measurement M →
        0 < (H.arena e).loss M) := by
  obtain ⟨f,hf,hfr⟩ := ordinary_test hr
  obtain ⟨H,hp,hH⟩ := h.stages (checkThrough_partrec hf)
  refine ⟨H,hp.printed,fun e => ⟨?_,?_,?_⟩⟩
  · intro hy
    apply (hH e).1.true_prefix
    intro n
    apply (checkThrough_dom f e n).mpr
    intro i _
    obtain ⟨j,hj⟩ := hy i
    exact ⟨j,(hfr _).mpr hj⟩
  · rintro ⟨i,hi⟩
    apply (hH e).1.false_prefix
    intro κ
    refine ⟨i,fun hw => ?_⟩
    obtain ⟨j,hj⟩ := (checkThrough_dom f e (κ+i)).mp hw i (Nat.le_add_left _ _)
    exact hi j ((hfr _).mp hj)
  intro d hd M hm
  exact ((H.arena e).loss_nonneg hm).lt_of_ne ((hH e).2 d hd M hm).symm

end BoundaryDomains.Effective
