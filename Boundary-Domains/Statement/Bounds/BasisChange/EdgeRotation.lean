import Statement.Bounds.LayerPrice.SliceData

/-! # Unitary changes on rectangular edge blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

def edgeBlock (X : EdgeSpace r) (i j : V) : Block ℂ (r i) (r j) :=
  of fun a b => X ⟨i,j,a,b⟩

def rotateEdges (D : ∀ i, Square (r i)) : EdgeSpace r →ₗ[ℝ] EdgeSpace r where
  toFun X := WithLp.toLp 2 fun ⟨i,j,a,b⟩ => ((D i)ᴴ * edgeBlock X i j * D j) a b
  map_add' X Y := by
    have h (i j : V) : edgeBlock (X+Y) i j = edgeBlock X i j + edgeBlock Y i j := by
      ext a b
      rfl
    ext ⟨i,j,a,b⟩
    simp [h,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    have h (i j : V) : edgeBlock (c • X) i j = c • edgeBlock X i j := by
      ext a b
      rfl
    ext ⟨i,j,a,b⟩
    simp [h,Matrix.mul_smul,Matrix.smul_mul]

end BoundaryDomains.Bounds.Budget
