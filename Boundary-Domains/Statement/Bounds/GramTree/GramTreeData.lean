import Statement.Foundations.Coefficients.EntriesData

/-! # Dimensions and coordinates over the four coefficient fields -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

def extra : Coeff → ℕ
  | .complex | .real => 0
  | .gaussian => 1
  | .rational => 3

/-- A. Meyer (1884), Part II, p. 222. Only integral diagonal forms
with four positive coefficients and one negative coefficient are used. -/
def MeyerDiagonal : Prop :=
  ∀ a b c d e : ℤ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
    ∃ u v w x y : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) ∧
      a*u^2 + b*v^2 + c*w^2 + d*x^2 = e*y^2

structure Column (F : Coeff) (P : Square d) (U : Block ℂ d 1) (x : ℂ) : Prop where
  field : Entries F U
  resides : P*U = U
  length : Uᴴ*U = x • (1 : Square 1)

structure Remaining (F : Coeff) (P Q : Square d) (U : Block ℂ d 1) : Prop where
  proj : IsProjection Q
  field : Entries F Q
  inside : P*Q = Q
  orth : Uᴴ*Q = 0
  rank : P.rank ≤ Q.rank + 1

end BoundaryDomains.Bounds.Bag
