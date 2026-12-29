import Theoretical.Foundations.FullWindow.AllowedVacancy
import Paper.Foundations.FullWindow.WideGame

/-! # The loss and value bounds on the graph of allowed answers -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

variable {U : Table G.vertices d}

theorem Arena.trimmed_strategy (h : Fits F G.trimmed.Adj z U) (hd : 0 < d) (hz : 0 ≤ z)
    (hn : ∀ x, (G.allowed x).Nonempty) (hs : ∀ x, (G.allowed x).card ≤ b)
    (ht : ((b:ℝ)-1)*z < 1) :
    ∃ M : Strategy m n d, Measurement M ∧ (∀ x a, a ∉ G.allowed x → M x a = 0) ∧
      G.loss M ≤ (m:ℝ)-score U + (b:ℝ)^2*(4*b-3)^2*z^2 := by
  have hb := (card_pos.mpr (hn ⟨0,G.questions⟩)).trans_le (hs _)
  obtain ⟨M,hm,ho,hl⟩ := retained_strategy (Arena.pad_fits h hz) hd hz hb ht hn hs
    (Arena.removed_zero U)
  rw [Arena.pad_score U hd,Nat.cast_add,Nat.cast_one] at hl
  exact ⟨M,hm,ho,by linarith⟩

theorem Arena.trimmed_window (G : Arena m n) (hz : 0 ≤ z)
    (hn : ∀ x, (G.allowed x).Nonempty) (hs : ∀ x, (G.allowed x).card ≤ b)
    (ht : ((b:ℝ)-1)*z < 1) :
    envelope F G.trimmed.Adj z ≤ (m:ℝ)-1+G.syncValue + (b:ℝ)^2*(4*b-3)^2*z^2 := by
  refine envelope_le hz fun d hd U h => ?_
  obtain ⟨M,hm,_,hl⟩ := Arena.trimmed_strategy h hd hz hn hs ht
  linarith [G.sync_sound d hd M hm]

theorem Arena.trimmed_soft (G : Arena m n) :
    soft F G.trimmed.Adj ≤ (m:ℝ)-1+G.syncValue := by
  have hs : 1 + soft F G.trimmed.Adj ≤ soft F G.graph.Adj := by
    apply le_soft
    intro z hz
    refine (add_le_add (le_refl _) (soft_le_envelope F G.trimmed.Adj hz)).trans ?_
    rw [add_comm,← le_sub_iff_add_le]
    refine envelope_le hz.le fun d hd U h => ?_
    have hu := (Arena.pad_fits h hz.le).le_envelope hd
    rw [Arena.pad_score U hd] at hu
    linarith
  have hi := hs.trans G.reverse_game
  rw [Nat.cast_add,Nat.cast_one] at hi
  linarith

end BoundaryDomains.Saturation
