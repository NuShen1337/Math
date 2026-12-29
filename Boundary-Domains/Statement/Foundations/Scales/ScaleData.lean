import Statement.Inverse.Programs.FactorData

/-! # Rational similarities and the two blocks of a column splitting -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

def HasScale (F : Coeff) (c : ℚ) (d : ℕ) : Prop :=
  ∃ T : Square d, (∀ i j, F.admits (T i j)) ∧ Tᴴ*T = (c:ℂ) • (1 : Square d)

def highRows (Y : Block ℂ (m+n) k) : Block ℂ m k := Y.submatrix (Fin.castAdd n) id

def lowRows (Y : Block ℂ (m+n) k) : Block ℂ n k := Y.submatrix (Fin.natAdd m) id

def padRows (n : ℕ) (Y : Block ℂ m k) : Block ℂ (m+n) k :=
  Matrix.of fun i j => Fin.addCases (fun x => Y x j) (fun _ => 0) i

end BoundaryDomains.Factor
