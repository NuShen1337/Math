import Statement.Foundations.FiniteDecision.ElevenData
import Paper.Inverse.Recovery.GlobalRecovery
import Paper.Inverse.Shortening.Shortening
import Paper.Inverse.FiniteTrace.SourceFactor
import Paper.Inverse.Programs.OrderWindow

/-! # Passing the eleven-axis deficit through the tracial limit -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Filter

variable [Fintype J] [Fintype V] (f : J → Expr V)
  {p : Fin (rows f).length → Row (Wires f)}

theorem read_ideal
    (h : ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j)) :
    limiting .complex f ≤ (globalQuota p : ℝ) - soft .complex (globalEdge p) := by
  rw [← same_limit f]
  apply read_limiting (by decide : 0 < 11) (by norm_num : (0:ℝ) < 2^107)
    (by norm_num : (0:ℝ) < 1/2^102)
  intro z hz ht d hd
  exact global_reverse (shorten f) (fun j => h j) hd hz ht

theorem limit_model
    (h : ∀ j, ∀ {m : ℕ} (X : Table (Wires f) m), (p j).value X = eval X (shorten f j))
    (hs : globalQuota p ≤ soft .complex (globalEdge p))
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    ∃ X : V → Tracial.Product w, (∀ i, X i ∈ unitary (Tracial.Product w)) ∧
      ∀ j, Tracial.polynomial X (f j) = 0 := by
  have ha := (read_ideal f h).trans (sub_nonpos.mpr hs)
  have hb := (best_nonneg .complex f 1).trans (best_le_limiting .complex f one_pos)
  exact (Tracial.equations_iff f w hw).mp ((limiting_iff_model .complex f).mp (ha.antisymm hb))

end BoundaryDomains.FiniteTest
