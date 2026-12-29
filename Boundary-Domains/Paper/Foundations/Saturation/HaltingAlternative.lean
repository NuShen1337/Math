import Statement.Foundations.Oracle.JumpData
import Theoretical.Foundations.GameLoss.PositiveLimit
import Theoretical.Foundations.GamePerfect.MatrixPerfect
import Statement.Foundations.Padded.PaddedModel

/-! # An attained perfect order or a uniform gap at positive windows -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem Arena.constant (G : Arena m n) (e : ℕ)
    (hy : Effective.Halt e → G.perfect) (hn : ¬Effective.Halt e → G.sound (1/2)) : Constant G.graph (m+1) (Effective.Halt e) := by
  refine ⟨Nat.succ_pos _,Fintype.card_pos,?_,fun hh => Arena.hits (hy hh),?_⟩
  · intro z hz hs
    rw [volume_card] at hs
    exact G.cap hz hs
  · intro hh z hz hs
    rw [volume_card] at hs
    exact Arena.uniform_half (hn hh) hz hs

theorem Arena.halting_signal (G : Arena m n) (e : ℕ)
    (hy : Effective.Halt e → G.perfect) (hn : ¬Effective.Halt e → G.sound (1/2)) :
    (Effective.Halt e → strict .complex G.graph.Adj = ((m+1:ℕ):ℝ) ∧
      soft .complex G.graph.Adj = ((m+1:ℕ):ℝ)) ∧
    (¬Effective.Halt e → strict .complex G.graph.Adj ≤ soft .complex G.graph.Adj ∧
      soft .complex G.graph.Adj ≤ ((m+1:ℕ):ℝ)-1/2) := by
  have hsa := strict_le_soft .complex G.graph.Adj
  refine ⟨fun hh => ?_,fun hh => ⟨hsa,Arena.limiting (hn hh)⟩⟩
  obtain ⟨d,hd,he⟩ := Arena.hits (hy hh)
  obtain ⟨L,hL,hl⟩ := optimum_attained .complex G.graph.Adj d (le_refl 0)
  have hu : ((m+1:ℕ):ℝ) ≤ strict .complex G.graph.Adj := (hl.trans he).ge.trans
    (hL.le_envelope hd)
  exact ⟨le_antisymm G.strict_le hu,le_antisymm G.soft_le (hu.trans hsa)⟩

end BoundaryDomains.Saturation
