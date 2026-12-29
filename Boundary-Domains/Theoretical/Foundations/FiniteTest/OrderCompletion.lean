import Theoretical.Foundations.FiniteTest.QueryMeaning
import Theoretical.Foundations.RealSampling.SampleEvaluation
import Theoretical.Foundations.Tables.DirectSum

/-! # An algebraic optimum at the selected order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {real : Bool} {T : Graph} {z t : ℚ}

theorem decoded_coordinates (x : Assignment) (hx : ∀ i, IsAlgebraic ℚ (x i)) (d : ℕ)
    (T : Graph) (a : Fin T.n) (i j : Fin d) :
    IsAlgebraic ℚ (decoded x T d a i j).re ∧ IsAlgebraic ℚ (decoded x T d a i j).im :=
  ⟨hx (1,a.val,0,i.val,j.val,0),hx (1,a.val,0,i.val,j.val,1)⟩

theorem sample_order (real : Bool) (T : Graph)
    (hd : 0 < d) (hz : 0 ≤ z) :
    ∃ P : Table (Fin T.n) d, Fits (field real) T.G.Adj z P ∧
      score P = optimum (field real) T.G.Adj d z ∧
      ∀ a i j, IsAlgebraic ℚ (P a i j).re ∧ IsAlgebraic ℚ (P a i j).im := by
  let t := (peakRank (field real) T.G.Adj z d : ℚ) / d
  have he : (t : ℝ) = optimum (field real) T.G.Adj d z := by
    rw [optimum_eq_peakRank _ _ _ (show 0 ≤ (z:ℝ) by exact_mod_cast hz)]
    simp [t]
  obtain ⟨x,hx,hp⟩ := realSampling _ ((formula_iff real T hd hz t).mpr he.le)
  obtain ⟨hf,hr⟩ := extract hd hz hp
  exact ⟨_,hf,hf.le_optimum.antisymm (he.symm.trans_le hr),decoded_coordinates x hx _ _⟩

end BoundaryDomains.FiniteTest
