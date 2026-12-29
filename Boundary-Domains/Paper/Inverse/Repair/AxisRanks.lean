import Paper.Inverse.Repair.CorrectedGrid
import Statement.Inverse.Repair.FrameData
import Theoretical.Inverse.Cells.SwapRanks

/-! # The same corrected frame is used on every arm of the star -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

theorem Repairs.reader_rank {Q : Choices R K d} (h : Repairs D P z Q)
    (hp : Fits F D.edge z P) {r : R} (hc : ReaderCost D P z a r)
    (ht : Permits a 25670) :
    |((Q.base (D.host r) (D.pair r).src).rank:ℝ) -
       (Q.base (D.host r) (D.pair r).dst).rank| ≤ a.charge 25670 := by
  have he := (h.related hp hc).rank_error ht
  simp only [firstAxis,active,Function.comp_apply,Choices.panel,dite_true,
    AxisPair.place] at he
  exact he

theorem Repairs.star_rank {P : Table (Site R K) (11*m)} {Q : Choices R K (11*m)}
    (h : Repairs D P z Q) (hp : Fits F D.edge z P) {k : K}
    (hc : StarCost D P z a k) (ht : Permits a 25670) (i : Axis) :
    |((Q.base k i).rank:ℝ)-m| ≤ 2*a.charge 25670 := by
  have hf := (h.base k).clique.full_iff.mpr (h.base k).full
  apply average_rank hf _ i
  intro j
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [sub_self,abs_zero]
    have hv := a.valid
    cases he : a.method <;> simp only [Allowance.charge,he] <;> positivity
  · obtain ⟨r,he,hg,hr⟩ := hc t
    have hu := h.reader_rank hp hr ht
    rw [he,hg] at hu
    exact hu

end BoundaryDomains.Compiler
