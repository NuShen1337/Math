import Theoretical.Inverse.RewardModel.ReadCell
import Theoretical.Inverse.SoftRegisters.PositionCodes

/-! # Only the compressed diagonal block is read by the sensor -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem sensor_compress (V : Square (d*m)) (i : Fin m) :
    (slot d i)ᴴ * sensor V * slot d i = sensor ((slot d i)ᴴ*V*slot d i) := by
  simp only [sensor,defect,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,conjTranspose_neg,conjTranspose_mul,
    conjTranspose_conjTranspose,slot_self,Matrix.mul_assoc]

theorem label_read [NeZero G.len] (V : Square (d*G.len)) (i : Fin n)
    (hp : IsProjection P) (he : V*slot d (G.label i) =
      slot d (G.label i) * Residual.reflect P) :
    answersAt (slotProjection d (0 : Fin G.len)) (cycleStep d G.len) V i = place 0 P := by
  rw [answersAt,show i.val = (G.label i).val by rfl,read_slot,sensor_compress,
    Matrix.mul_assoc,he,← Matrix.mul_assoc,slot_self,Matrix.one_mul,sensor_sign hp]

theorem extra_read [NeZero G.len] (V : Square (d*G.len)) (a : G.cross)
    (he : V*slot d (G.check a) = slot d (G.check a)*X + slot d (G.pad a)*Y) :
    G.cert (slotProjection d (0 : Fin G.len)) (cycleStep d G.len) V a.val = place 0 X := by
  rw [Game.cert,dite_eq_left a.property,read_slot,Matrix.mul_assoc,he,Matrix.mul_add,
    ← Matrix.mul_assoc,slot_self,Matrix.one_mul,← Matrix.mul_assoc,slot_ortho,
    ite_eq_right (Game.check_pad a a),Matrix.zero_mul,add_zero]

end BoundaryDomains.Payment
