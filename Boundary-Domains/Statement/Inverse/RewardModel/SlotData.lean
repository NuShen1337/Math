import Statement.Inverse.RewardModel.RewardData

/-! # Slot embeddings and their block diagonal sum -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

def place (i : Fin n) (A : Square d) := slot d i * A * (slot d i)ᴴ

def bank (f : Fin n → Square d) := ∑ i, place i (f i)

end BoundaryDomains.Payment
