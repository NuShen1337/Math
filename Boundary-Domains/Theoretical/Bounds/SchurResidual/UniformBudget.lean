import Theoretical.Bounds.SchurResidual.ResidualBits

/-! # Replacing individual orders and denominators by the two enumeration caps -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

variable {D B : ℕ}

theorem scale_order (hb : b ≤ B) :
    scaleBits b p q ≤ scaleBits B p q := by
  have h : b.size ≤ B.size := Nat.size_le.mpr (hb.trans_lt (Nat.size_le.mp le_rfl))
  exact max_le_max h le_rfl

theorem caps_state (hd : d ≤ D) (hb : b ≤ B) :
    stateBits d (residualBits d (scaleBits b p q)) ≤
      stateBits D (residualBits D (scaleBits B p q)) := by
  have hs := scale_order (p:=p) (q:=q) hb
  unfold stateBits minorExp entryExp clearExp residualBits operandExp
  gcongr

theorem caps_work (hd : d ≤ D) (hb : b ≤ B) :
    workBits d (residualBits d (scaleBits b p q)) ≤
      workBits D (residualBits D (scaleBits B p q)) := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (caps_state hd hb)) _

end BoundaryDomains.Bounds.Schur
