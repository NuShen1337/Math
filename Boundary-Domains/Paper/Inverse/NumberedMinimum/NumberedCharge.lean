import Statement.Inverse.NumberedMinimum.MinimumPrinter
import Theoretical.Inverse.NumberedMinimum.OrderedReserve
import Paper.Inverse.CompilerEstimates.LabeledCosts

/-! # The printed compiler writes before and after the coefficient reserve -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short Compiler Compiler.SharpCode
open scoped Classical

variable {V J : Type} {A B : Diagram} {d n : ℕ} {z : ℝ}

theorem described_same [Fintype V] [Fintype J] [Encodable V] [Encodable J] [IndexOrder J]
    (f : J → Expr V) (S : J → Network V) (hS : S = equations (Minimum.reserved f))
    (c : ∀ j, Encodable (S j).Aux) (hd : 0 < d) (hz : 0 ≤ z) :
    let p := describe S c
    (p.countValue:ℝ) - optimum .complex p.diagram.G.Adj (11*d) z ≤ price .complex f d z := by
  subst S
  let p := describe (equations (Minimum.reserved f)) c
  have hq : p.countValue = quota p.table (2^240) :=
    budget_eq p.index (Equiv.refl _) p.table _
  have he : optimum .complex p.diagram.G.Adj (11*d) z =
      optimum .complex (sharpGraph p.table (2^240)) (11*d) z :=
    output_optimum p.index (Equiv.refl _) p.table _ _ _ _
  dsimp only
  rw [hq,he]
  exact (sharp_price p.table (shorten (Minimum.reserved f)) (2^240)
    (fun j => numbered_row (Minimum.reserved f) j) hd hz).trans (ordered_write f d hz)

theorem Input.unchanged_window (A : Input) (hd : 0 < d) (hz : 0 ≤ z) :
    (A.reserveRows.quota:ℝ) - optimum .complex A.reserveRows.diagram.G.Adj (11*d) z ≤
      price .complex A.expr d z := by
  let := byCode A.J
  let := Encodable.decidableEqOfEncodable A.V
  exact described_same A.expr _ (circuits_eq (Minimum.reserved A.expr))
    (fun j => rowCircuitCode (Minimum.reserved A.expr j)) hd hz

theorem Input.complex_ledger (A : Input) :
    (∀ d, 0 < d → (A.quota:ℝ) - optimum .complex A.diagram.G.Adj (11*d) 0 =
      price .complex A.expr d 0) ∧
    (A.quota:ℝ) - strict .complex A.diagram.G.Adj = best .complex A.expr 0 ∧
    (A.quota:ℝ) - soft .complex A.diagram.G.Adj = Program.limiting .complex A.expr := by
  obtain ⟨_,hk,h⟩ := A.window_bounds
  obtain ⟨a,b,c,_⟩ := cost_endpoints (by decide : 0 < (11:ℕ)) (zero_lt_one.trans_le hk)
    (by norm_num : (0:ℝ) < 1/2^102) h
  exact ⟨a,b,c⟩

theorem Input.reserve_ledger (A : Input) :
    let T := A.reserveRows
    (∀ d, 0 < d → (T.quota:ℝ) - optimum .complex T.diagram.G.Adj (11*d) 0 =
      price .complex A.expr d 0) ∧
    (T.quota:ℝ) - strict .complex T.diagram.G.Adj = best .complex A.expr 0 ∧
    (T.quota:ℝ) - soft .complex T.diagram.G.Adj = Program.limiting .complex A.expr := by
  have ha (d : ℕ) (z : ℝ) : price .complex A.reserveRows.expr d z = price .complex A.expr d z :=
    Minimum.reserve_price _ _ _
  have hb (z : ℝ) : best .complex A.reserveRows.expr z = best .complex A.expr z := by
    simp only [best,ha]
  have hc : Program.limiting .complex A.reserveRows.expr = Program.limiting .complex A.expr := by
    simp only [limiting,hb]
  simpa only [hc,hb,ha] using A.reserveRows.complex_ledger

end BoundaryDomains.CodeGraph
