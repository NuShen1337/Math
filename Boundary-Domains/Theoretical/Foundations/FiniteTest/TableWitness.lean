import Statement.Foundations.FiniteTest.RealAssignment

/-! # The coordinate assignments recover the supplied matrices unchanged -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} (P : Table (Fin T.n) d)
  (L : Fin T.n → Fin T.n → Square d) (r : ℝ)

theorem table_unpack :
    decoded (pack T d P L r) T d = P := by
  ext a i j
  simp [decoded,pack,mat,input,coords,join,Term.evaluate,a.isLt]

theorem factor_unpack (a b : Fin T.n) :
    factorAt (pack T d P L r) d a.val b.val = L a b := by
  ext i j
  simp [factorAt,pack,mat,gram,coords,join,Term.evaluate,a.isLt,b.isLt]

theorem slack_unpack : slack.evaluate (pack T d P L r) = r := by
  simp [slack,pack,Term.evaluate]

end BoundaryDomains.FiniteTest
