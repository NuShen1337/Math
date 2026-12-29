import Theoretical.Foundations.GamePerfect.ZeroEvents
import Theoretical.Foundations.GamePerfect.MatrixVanishing

/-! # A tracial strategy of loss zero gives a strict table of the same order -/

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

theorem Arena.tracial_vanish (hm : Measurement M) (hd : 0 < d)
    (hl : G.loss M = 0) (hr : G.rejects x y a b) : M x a*M y b = 0 := by
  have hi : (1:Square d) ≠ 0 := by
    intro h
    have hr := congrArg Matrix.rank h
    rw [rank_one,rank_zero,Fintype.card_fin] at hr
    omega
  have h := Arena.zero_event hi ((maximal_loss G hm).trans hl) hr
  simpa using h

theorem Arena.tracial_hit (hm : Measurement M) (hd : 0 < d)
    (hl : G.loss M = 0) : optimum .complex G.graph.Adj d 0 = ((m+1:ℕ):ℝ) := by
  have hf := perfect_table hm (fun _ _ _ _ h => Arena.tracial_vanish hm hd hl h)
  obtain ⟨N,hN,he⟩ := optimum_attained .complex G.graph.Adj d (le_refl 0)
  refine le_antisymm (he.ge.trans ((hN.le_envelope hd).trans G.strict_le)) ?_
  exact (full_score hm hd).ge.trans hf.le_optimum

end BoundaryDomains.Saturation
