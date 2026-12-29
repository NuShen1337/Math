import Statement.Inverse.Programs.FactorData

/-! # Whole-space averages, with the same multiplier for every order -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

def multiplier : Coeff → ℕ
  | .complex => 1
  | .real => 2
  | .gaussian => 4
  | .rational => 8

def AverageOrder (F : Coeff) (k : ℕ) : Prop :=
  ∀ m, 0 < m → ∀ C : Square m, (∀ i j, F.admits (C i j)) → ‖C‖ ≤ 1 →
    ∃ U V : unitary (Square (m*k)), (∀ i j, F.admits (U.val i j)) ∧
      (∀ i j, F.admits (V.val i j)) ∧ U.val + V.val = (2:ℂ) • repeatMap k C

end BoundaryDomains.Factor
