import Theoretical.Inverse.ArenaTransfer.ContestEffective

/-! # Recovering the owner of a label as a bounded membership test -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

variable {L : ℕ → Contest}

theorem owner_membership (C : Contest) (i j : ℕ) :
    (∃ a : Fin C.labels, a.val = i ∧ (C.game.owner a).val = j) ↔
      i < C.labels ∧ C.ownerAt i = j := by
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨a.isLt,by simp only [Contest.ownerAt,a.isLt,↓reduceDIte]⟩
  · rintro ⟨hi,h⟩
    exact ⟨⟨i,hi⟩,rfl,by simpa only [Contest.ownerAt,hi,↓reduceDIte] using h⟩

theorem ContestData.owner_test (h : ContestData L) :
    Computes Zero (fun z : ℕ × ℕ × ℕ => ∃ a : Fin (L z.1).labels,
      a.val = z.2.1 ∧ ((L z.1).game.owner a).val = z.2.2) := by
  have hq : Run Zero (fun z : ℕ × ℕ × ℕ => (L z.1).ownerAt z.2.1) :=
    h.owner.comp (Run.fst.pair Run.snd.left)
  exact ((Run.snd.left.nlt (h.labels.comp Run.fst)).and (hq.neqNat Run.snd.right)).ext
    fun _ => (owner_membership _ _ _).symm

end BoundaryDomains.Controller
