import Statement.Inverse.LayerPrice.LayerData
import Theoretical.Inverse.LayerPrice.CarryShift

/-! # Unitaries and rational marks realizing the price on all copies -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem pay_copies [NeZero k] {w : ℚ} (h : ∃ m : ℕ, (k:ℚ)*w=m)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : IsProjection X) (he : Entries F X) :
    CanPay F ((w:ℂ) • amplify k X) := by
  have hc := InBox.of_unit (cycle_unitary d k) (cycle_field F d k)
  have hg := mark_box (k:=k) (fraction_bounds w) (InBox.proj hx he)
  have hp (i : Fin k) : 0 ≤ dropBit w i ∧ dropBit w i ≤ 1 := by
    rcases drop_bit w i with e|e <;> simp [e]
  exact ⟨mark (dropBit w) X,(cycleStep d k)ᴴ,mark (fraction w) X*cycleStep d k,
    drop_proj _ hx,(mark_box hp (InBox.proj hx he)).field,hc.adj,hg.mul hc,carry_shift h hw hw' X⟩

end BoundaryDomains.Controller
