import Theoretical.Foundations.GamePerfect.TracialLoss
import Theoretical.Foundations.GamePerfect.TracialWitness
import Theoretical.Foundations.GameLoss.TotalLoss

/-! # Exact graph attainment at a fixed order is equivalent to zero tracial loss -/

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

theorem Arena.attains_iff (G : Arena m n) (hd : 0 < d) :
    optimum .complex G.graph.Adj d 0 = ((m+1:ℕ):ℝ) ↔
      ∃ M : Strategy m n d, Measurement M ∧ G.loss M = 0 := by
  constructor
  · intro h
    obtain ⟨L,hL,he⟩ := optimum_attained .complex G.graph.Adj d (le_refl 0)
    obtain ⟨M,hm,hl⟩ := table_strategy hL hd le_rfl (by simp)
    refine ⟨M,hm,le_antisymm ?_ (G.loss_nonneg hm)⟩
    simpa [he,h] using hl
  · rintro ⟨M,hm,hl⟩
    exact Arena.tracial_hit hm hd hl

theorem Arena.no_attainment (G : Arena m n)
    (hn : ∀ d, 0 < d → ∀ M : Strategy m n d, Measurement M → 0 < G.loss M)
    (hd : 0 < d) : optimum .complex G.graph.Adj d 0 < ((m+1:ℕ):ℝ) := by
  obtain ⟨L,hL,he⟩ := optimum_attained .complex G.graph.Adj d (le_refl 0)
  refine lt_of_le_of_ne (he.ge.trans ((hL.le_envelope hd).trans G.strict_le)) ?_
  intro hh
  obtain ⟨M,hm,hl⟩ := (G.attains_iff hd).mp hh
  exact (hn _ hd _ hm).ne' hl

end BoundaryDomains.Saturation
