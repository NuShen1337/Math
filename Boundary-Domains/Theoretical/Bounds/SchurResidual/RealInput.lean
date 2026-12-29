import Statement.Bounds.SchurResidual.IntegerInput

/-! # Embedding ordinary integer matrices and preserving transposition -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem embed_mul (X Y : IntegerArray d) : embed (X*Y) = embed X * embed Y := by
  exact Matrix.map_mul

theorem embed_sub (X Y : IntegerArray d) : embed (X-Y) = embed X - embed Y := by
  exact map_sub (Int.castRingHom GaussianInt).mapMatrix X Y

theorem embed_smul (c : ℤ) (X : IntegerArray d) :
    embed (c • X) = (c:GaussianInt) • embed X := by
  apply Matrix.ext
  intro i j
  change ((c * X i j : ℤ) : GaussianInt) = (c:GaussianInt) * (X i j:GaussianInt)
  exact Int.cast_mul _ _

theorem embed_one : embed (1 : IntegerArray d) = 1 := by
  exact map_one (Int.castRingHom GaussianInt).mapMatrix

theorem embed_transpose (X : IntegerArray d) :
    embed Xᵀ = (embed X)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [embed]

theorem present_embed (X : IntegerArray d) :
    present (embed X) = (rational X,0) := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j <;> simp [present,embed,rational]

end BoundaryDomains.Bounds.Schur
