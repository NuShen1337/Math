import Theoretical.Inverse.ContestWords.EffectiveInner
import Theoretical.Inverse.PrintLanguage.TestBlocks

/-! # Within-question tests appear once in increasing order -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem mem_inside (x : Request) (C : Contest) :
    x ∈ pairRows C.labels (inside C) Request.edge ↔
      ∃ a ∈ C.game.inner, x=.edge a.1.val a.2.val := by
  rw [mem_pairs]
  constructor
  · rintro ⟨i,hi,j,hj,he,rfl⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),(inside_fin _ _).mp he,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,a.1.isLt,_,a.2.isLt,(inside_fin _ _).mpr ha,rfl⟩

end BoundaryDomains.Counter
