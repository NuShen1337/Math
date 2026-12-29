import Theoretical.Inverse.LayerPrice.SlotWeights
import Theoretical.Inverse.LayerPrice.CarryStep
import Theoretical.Inverse.LayerPrice.AmplifyUnit

/-! # The mark of a projection is again a projection at the carry sites -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem mark_box {a : Fin k → ℚ} (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (g : InBox F X) :
    InBox F (mark a X) :=
  (InBox.mk (weights_field d a F) (weights_norm d h)).mul (g.rep k)

theorem weights_commute (a : Fin k → ℚ) (X : Square d) :
    weights d a*amplify k X=amplify k X*weights d a := by
  apply slot_ext
  intro i
  rw [Matrix.mul_assoc,amplified_slot,← Matrix.mul_assoc,weights_slot,Matrix.smul_mul,
    Matrix.mul_assoc,weights_slot,Matrix.mul_smul,amplified_slot]

theorem weights_adj (a : Fin k → ℚ) (d : ℕ) : (weights d a)ᴴ=weights d a := by
  rw [weights,diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  rw [Pi.star_apply,star_ratCast]

theorem drop_proj (w : ℚ) (h : IsProjection X) : IsProjection (mark (k:=k) (dropBit w) X) := by
  constructor
  · rw [mark,conjTranspose_mul,← amplify_star,h.hermitian,weights_adj,weights_commute]
  · apply slot_ext
    intro i
    rw [Matrix.mul_assoc,mark_slot,Matrix.mul_smul,← Matrix.mul_assoc,mark_slot,Matrix.smul_mul,
      Matrix.mul_assoc,h.idem]
    rcases drop_bit w i with e|e <;> simp only [e,Rat.cast_one,Rat.cast_zero,zero_smul,one_smul]

end BoundaryDomains.Controller
