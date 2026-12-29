import Theoretical.Foundations.FiniteTestAssembly.ExpandPrice
import Paper.Foundations.FiniteDecision.ShortLimits

/-! # Reading the limiting presentation on the fixed tracial matrix sequence -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (L : I → Expr W)

open Filter

variable [Fintype J] [Fintype V] [Fintype I] {r : SectionRows L}
  (h : ∀ i, ∀ {d : ℕ} (X : Table (Wires L) d), (r i).value X = eval X (shorten L i))

include h

theorem assembled_limit :
    limiting .complex (family q L) ≤
      (globalQuota (sectionImage q L r):ℝ) - soft .complex (globalEdge (sectionImage q L r)) := by
  apply (family_limit q L).trans
  apply read_limiting (by decide : 0 < 11) (by norm_num : (0:ℝ) < 2^107)
    (by norm_num : (0:ℝ) < 1/2^102)
  intro z hz ht d hd
  exact global_reverse (sectionLaws q L) (fun j X => batch_value (widened q L) h j X) hd hz ht

theorem assembled_trace
    (hs : globalQuota (sectionImage q L r) ≤ soft .complex (globalEdge (sectionImage q L r)))
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    ∃ X : V → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
      ∀ j, Tracial.polynomial X (family q L j) = 0 := by
  have ha := (assembled_limit q L h).trans (sub_nonpos.mpr hs)
  have hb := (best_nonneg .complex (family q L) 1).trans
    (best_le_limiting .complex (family q L) one_pos)
  exact (Tracial.equations_iff _ w hw).mp ((limiting_iff_model _ _).mp (ha.antisymm hb))

end BoundaryDomains.Template
