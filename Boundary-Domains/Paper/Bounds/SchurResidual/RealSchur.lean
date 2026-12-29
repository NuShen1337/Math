import Theoretical.Bounds.SchurResidual.RealFormula
import Paper.Bounds.SchurResidual.SchurResidual
import Paper.Bounds.SchurTest.RealScreen

/-! # Testing the ordinary integer formula by the real Schur routine -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem edge_real (X Y : IntegerArray d) (b p q : ℕ) :
    edgeCheck b p q (embed X) (embed Y) = check (rational (symmetricTest b p q X Y)) := by
  rw [edgeCheck,residualCheck,← real_formula,present_embed,check]

theorem test_real (X Y : IntegerArray d) (hb : 0 < b) (hq : 0 < q) :
    check (rational (symmetricTest b p q X Y)) = true ↔
      ‖unpack b (embed X) * unpack b (embed Y)‖ ≤ (p:ℝ)/q := by
  rw [← edge_real,edge_correct _ _ hb hq]

theorem reject_real (X Y : IntegerArray d)
    (hr : edgeCheck b p q (embed X) (embed Y) = false) :
    ∃ x : Fin d → ℚ, x ⬝ᵥ rational (symmetricTest b p q X Y) *ᵥ x < 0 := by
  rw [edge_real] at hr
  exact rational_rejection (real_symmetric X Y b p q) hr

end BoundaryDomains.Bounds.Schur
