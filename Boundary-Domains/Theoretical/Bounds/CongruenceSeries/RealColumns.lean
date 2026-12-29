import Theoretical.Bounds.CongruenceSeries.IdealLetters
import Theoretical.Bounds.Letters.ChooseLetters

/-! # Conjugation and matrix multiplication under the real inclusion -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem embed_star (A : Mat s) : (embedReal A)ᴴ = embedReal Aᵀ := by
  ext i j
  simp [embedReal]

theorem embed_product (A B : Mat s) :
    embedReal (A*B) = embedReal A * embedReal B := by
  exact Matrix.map_mul (f := Complex.ofRealHom)

theorem embed_one : embedReal (1 : Mat s) = 1 := by
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem embed_inj {A B : Mat s} (h : embedReal A = embedReal B) : A=B := by
  ext i j
  exact Complex.ofReal_injective (congrArg (fun D : Square s => D i j) h)

end BoundaryDomains.Bounds.Capacity
