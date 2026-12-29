import Paper.Foundations.PrintedCorrection.WidthEstimate
import Theoretical.Inverse.Axes.Representatives
import Theoretical.Foundations.Tables.Endpoints

/-! # An upper bound before either the dimension or the window limit -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

theorem envelope_bound (F : Coeff) (k : ℕ)
    (hz : 0 ≤ z) (ht : z ≤ 1/(102680*((k:ℝ)+4)^2)) :
    envelope F (graph k (weight (k+4))).Adj z ≤ (quota (k+4):ℝ) - 4/((k:ℝ)+4) := by
  apply envelope_le hz
  intro d hd P hp
  have hf : Fits F (Compiler.byOccurrence tests label) z P :=
    ⟨hp.proj,hp.coeff,fun u v huv => hp.edge u v ((graph_iff u v).mpr (.inl huv))⟩
  obtain ⟨Q,hQ,he⟩ := Compiler.weighted_optimum F tests (label (k := k) (n := weight (k+4))) d hz
  refine hf.le_optimum.trans (he.ge.trans ?_)
  exact (le_add_of_nonneg_right (by positivity)).trans (positive_bound hQ hd hz ht)

theorem soft_bound (F : Coeff) (k : ℕ) :
    soft F (graph k (weight (k+4))).Adj ≤ (quota (k+4):ℝ) - 4/((k:ℝ)+4) := by
  have ht : 0 < 1/(102680*((k:ℝ)+4)^2) := by positivity
  exact (soft_le_envelope _ _ ht).trans (envelope_bound F k ht.le le_rfl)

end BoundaryDomains.PrintedCorrection
