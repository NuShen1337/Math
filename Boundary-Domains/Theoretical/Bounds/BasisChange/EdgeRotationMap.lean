import Statement.Bounds.BasisChange.EdgeRotation

/-! # The edge test intertwines all retained column rotations -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

theorem test_block (E : V → V → Prop) (W : Frames ℂ d r) (X : Square d) (i j : V) :
    edgeBlock (test E W X) i j = if E i j then (W i)ᴴ * X * W j else 0 := by
  ext a b
  by_cases he : E i j <;> simp [edgeBlock,test,he]

theorem test_rotation (E : V → V → Prop) (W : Frames ℂ d r) (D : ∀ i, Square (r i))
    (X : Square d) :
    test E (fun i => W i * D i) X = rotateEdges D (test E W X) := by
  ext ⟨i,j,a,b⟩
  change (if E i j then ((W i * D i)ᴴ*X*(W j * D j)) a b else 0) =
    ((D i)ᴴ * edgeBlock (test E W X) i j * D j) a b
  rw [test_block]
  by_cases he : E i j
  · simp only [he,↓reduceIte,conjTranspose_mul,Matrix.mul_assoc]
  simp [he]

end BoundaryDomains.Bounds.Budget
