import Theoretical.Inverse.LayerPrice.WeightedField
import Theoretical.Inverse.Division.CycleStep

/-! # A cyclic shift prices a scalar multiple of a projection exactly -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable [NeZero k] {w : ℚ}

theorem carry_shift (h : ∃ m : ℕ, (k:ℚ)*w=m) (hw : 0 ≤ w) (hw' : w ≤ 1) (X : Square d) :
    (w:ℂ) • amplify k X - mark (k:=k) (dropBit w) X =
      (cycleStep d k)ᴴ*(mark (fraction w) X*cycleStep d k) -
      mark (fraction w) X*cycleStep d k*(cycleStep d k)ᴴ := by
  have hz : cycleStep d k*(cycleStep d k)ᴴ=1 := (Unitary.mem_iff.mp (cycle_unitary d k)).2
  rw [Matrix.mul_assoc (mark (fraction w) X) _ _,hz,Matrix.mul_one]
  apply slot_ext
  intro i
  have he : (w:ℂ)-dropBit w i=(fraction w (i+1):ℂ)-fraction w i := by
    exact_mod_cast carry_step h hw hw' i
  rw [Matrix.sub_mul,Matrix.smul_mul,amplified_slot,mark_slot,← sub_smul,he,
    Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,cycle_slot,mark_slot,Matrix.mul_smul,
    ← Matrix.mul_assoc,reverse_cycle_slot,mark_slot,sub_smul]

end BoundaryDomains.Controller
