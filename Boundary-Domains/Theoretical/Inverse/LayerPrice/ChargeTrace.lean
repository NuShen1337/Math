import Statement.Inverse.LayerPrice.LayerData
import Theoretical.Inverse.LayerPrice.AmplifyUnit

/-! # The projection pays exactly the trace -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem Receipt.cost {P : Square d} (h : Receipt F A P X Y) : A.trace.re = (P.rank:ℝ) := by
  have ht := congrArg Matrix.trace h.exactCost
  rw [trace_sub,trace_sub,trace_mul_comm X Y,sub_self,sub_eq_zero,h.proj.trace_eq_rank] at ht
  rw [ht,Complex.natCast_re]

theorem Receipt.bill_zero {H B P : Square d} (h : Receipt F (missing H B) P X Y) :
    bill H B P X Y = 0 := by rw [bill,h.exactCost,sub_self]

theorem pay_zero (F : Coeff) (d : ℕ) : CanPay F (0:Square d) :=
  ⟨0,0,0,⟨by rw [conjTranspose_zero],by rw [Matrix.zero_mul]⟩,Entries.zero _,
    .zero _,.zero _,by simp⟩

end BoundaryDomains.Controller
