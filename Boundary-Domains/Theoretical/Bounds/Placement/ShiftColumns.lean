import Theoretical.Bounds.Calibration.CalibrationWrite
import Theoretical.Foundations.Coefficients.Alignment
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Simultaneous transport of two columns by their joint Gram matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem columns_field (ha : Entries F A) (hb : Entries F B) : Entries F (fromCols A B) := by
  rintro i (j|j)
  · exact ha i j
  · exact hb i j

theorem columns_gram (h₁ : Aᴴ*A=Xᴴ*X) (h₂ : Bᴴ*B=Yᴴ*Y) (h₃ : Aᴴ*B=Xᴴ*Y) :
    (fromCols A B)ᴴ * fromCols A B = (fromCols X Y)ᴴ * fromCols X Y := by
  have h₄ := congrArg Matrix.conjTranspose h₃
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose] at h₄
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg (fun M : Square s => M i j) h₁
  · exact congrArg (fun M : Square s => M i j) h₃
  · exact congrArg (fun M : Square s => M i j) h₄
  · exact congrArg (fun M : Square s => M i j) h₂

theorem columns_align (fa : Entries F A) (fb : Entries F B) (fx : Entries F X) (fy : Entries F Y)
    (h₁ : Aᴴ*A=Xᴴ*X) (h₂ : Bᴴ*B=Yᴴ*Y) (h₃ : Aᴴ*B=Xᴴ*Y) :
    ∃ U : unitary (Square d), Entries F U.val ∧ U.val*A = X ∧ U.val*B = Y := by
  obtain ⟨U,hu,he⟩ := Alignment.align (A := fromCols A B) (B := fromCols X Y)
    (F := F) (columns_field fa fb) (columns_field fx fy) (columns_gram h₁ h₂ h₃)
  refine ⟨U,hu,?_,?_⟩
  · ext i j
    exact congrArg (fun M : Matrix (Fin d) (Fin s ⊕ Fin s) ℂ => M i (.inl j)) he
  · ext i j
    exact congrArg (fun M : Matrix (Fin d) (Fin s ⊕ Fin s) ℂ => M i (.inr j)) he

end BoundaryDomains.Bounds.Capacity
