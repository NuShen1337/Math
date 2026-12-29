import Theoretical.Foundations.Correction.CorrectionOrder
import Paper.Foundations.Correction.LocalBalance
import Theoretical.Inverse.Axes.Representatives
import Theoretical.Foundations.Tables.Endpoints

/-! # An all-order upper bound for a common positive tolerance -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem corrected_envelope (F : Coeff) (hz : 0 ≤ z) (ht : 25670*z < 1)
    (hw : ((k:ℝ)+1)*z < 1) (hn : 102848 ≤ n) :
    envelope F (graph k n).Adj z ≤ (cap k n:ℝ) - 4 / ((k:ℝ)+1) := by
  apply envelope_le hz
  intro d hd P hp
  have hf : Fits F (Compiler.byOccurrence tests label) z P :=
    ⟨hp.proj,hp.coeff,fun u v huv => hp.edge u v ((graph_iff u v).mpr (.inl huv))⟩
  obtain ⟨Q,hQ,he⟩ := Compiler.weighted_optimum F tests (label (k := k) (n := n)) d hz
  exact hf.le_optimum.trans (he.ge.trans (score_bound hQ hd hz ht hw hn (balance hQ hz ht)))

theorem corrected_soft (F : Coeff) (k : ℕ) (hn : 102848 ≤ n) :
    soft F (graph k n).Adj ≤ (cap k n:ℝ) - 4 / ((k:ℝ)+1) := by
  let t := (1:ℝ) / (25671+k)
  have hz : 0 < t := by unfold t; positivity
  apply (soft_le_envelope _ _ hz).trans
  apply corrected_envelope F hz.le _ _ hn <;> unfold t <;> field_simp <;> linarith

end BoundaryDomains.Correction
