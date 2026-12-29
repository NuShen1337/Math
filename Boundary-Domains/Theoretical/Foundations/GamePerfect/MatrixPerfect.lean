import Theoretical.Foundations.GamePerfect.MatrixVanishing

/-! # A strict optimum in finite order for the halting case -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem Arena.hits (ht : G.perfect) :
    ∃ d, 0 < d ∧ optimum .complex G.graph.Adj d 0 = ((m+1:ℕ):ℝ) := by
  obtain ⟨d,hd,M,hM,hv⟩ := Arena.perfect_rows ht
  have hm := perfect_table hM hv
  obtain ⟨N,hN,he⟩ := optimum_attained .complex G.graph.Adj d (le_refl 0)
  exact ⟨d,hd,le_antisymm (he.ge.trans ((hN.le_envelope hd).trans G.strict_le))
    ((full_score hM hd).ge.trans hm.le_optimum)⟩

end BoundaryDomains.Saturation
