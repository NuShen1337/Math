import Paper.Foundations.FiniteTestTemplates.TemplateReadout
import Paper.Foundations.FiniteDecision.InvSound
import Paper.Foundations.FiniteDecision.ShortLimits

/-! # From the limiting score to bounded scalar feasibility -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Filter
set_option synthInstance.maxSize 2048

variable [Fintype V] [Fintype J] (q : J → Clause V) {r : FixedRows}

theorem layout_limit (h : Realizes r) :
    limiting .complex (presentation q) ≤
      (globalQuota (columns q r):ℝ) - soft .complex (globalEdge (columns q r)) := by
  apply (limit_cost q).trans
  apply read_limiting (by decide : 0 < 11) (by norm_num : (0:ℝ) < 2^107)
    (by norm_num : (0:ℝ) < 1/2^102)
  intro z hz ht d hd
  exact global_reverse (stacked q (shorten laws)) (fun j X => column_value q h j X) hd hz ht

theorem at_limit (h : Realizes r)
    (hs : globalQuota (columns q r) ≤ soft .complex (globalEdge (columns q r))) :
    Solvable q := by
  let w := Ultrafilter.of (atTop : Filter ℕ)
  have hf : (w : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ha := (layout_limit q h).trans (sub_nonpos.mpr hs)
  have hb := (best_nonneg .complex (presentation q) 1).trans
    (best_le_limiting .complex (presentation q) one_pos)
  obtain ⟨X,hx,hm⟩ := (Tracial.equations_iff _ w hf).mp
    ((limiting_iff_model _ _).mp (ha.antisymm hb))
  exact inv_sound w hf hx hm

end BoundaryDomains.Template
