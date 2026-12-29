import Theoretical.Foundations.GamePerfect.ZeroEvents
import Statement.Foundations.GamePerfect.StrategyValue

/-! # The best synchronous success probability and the universal loss bound -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem Arena.vector_nonneg (G : Arena m n) (M N : Strategy m n d) (T : Square d) :
    0 ≤ G.vectorLoss M N T := by
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_) (energy_nonneg _)
  exact mul_nonneg (G.weight_nonneg _ _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    G.amplitude_nonneg _ _ _ _ _ _ _)

theorem Arena.loss_nonneg (G : Arena m n) (hm : Measurement M) : 0 ≤ G.loss M := by
  rw [← maximal_loss G hm]
  exact G.vector_nonneg _ _ _

theorem Arena.sync_sound (G : Arena m n) : G.sound (1-G.syncValue) := by
  intro d hd M hm
  rw [sub_le_comm,Arena.syncValue]
  refine le_csSup ⟨1,?_⟩ ⟨d,hd,M,hm,rfl⟩
  rintro _ ⟨_,_,N,hn,rfl⟩
  exact sub_le_self _ (G.loss_nonneg hn)

end BoundaryDomains.Saturation
