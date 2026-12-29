import Theoretical.Foundations.GameRepair.RecoveryBound
import Theoretical.Foundations.Saturation.QuestionRows

/-! # Correcting all question cliques in the original physical dimension -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem correct_answer_row (h : Fits F G.graph.Adj z L) (hz : 0 ≤ z)
    (hs : 16*volume m n*z ≤ 1) (x : Fin m) :
    ∃ N : Table (Fin n) d, Clique N ∧ (∀ a, (N a).rank = (answers L x a).rank) ∧
      ∀ a, ‖(1-N a)*answers L x a‖^2 ≤ 4*n*z^2 := by
  have hM := row_fits h x
  have hm : Controlled univ (answers L x) z :=
    ⟨fun a _ => hM.proj a,fun a _ b _ => hM.edge a b⟩
  obtain ⟨N,hN⟩ := hm.repair hz (by simpa using G.row_radius hz hs)
  simp only [card_univ,Fintype.card_fin] at hN
  exact ⟨N,⟨fun a => hN.proj a (mem_univ _),fun a b =>
    hN.orth a (mem_univ _) b (mem_univ _)⟩,fun a => hN.ranks _ (mem_univ a),
    fun a => hN.error _ (mem_univ a)⟩

end BoundaryDomains.Saturation
