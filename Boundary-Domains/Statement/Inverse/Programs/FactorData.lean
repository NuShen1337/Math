import Statement.Foundations.Experiments.Definitions

/-! # Multiplicity of an ordinary orthonormal frame after changing coefficients -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

def copies : Coeff → ℕ
  | .complex | .real => 1
  | .gaussian => 2
  | .rational => 4

def repeatMap (k : ℕ) (A : Block ℂ m n) : Block ℂ (m*k) (n*k) :=
  reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin k => A)

end BoundaryDomains.Factor
