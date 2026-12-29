import Statement.Bounds.Letters.MomentData

/-! # Adjoints and ordinary left-to-right multiplication in the chart -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem reverse_value (D : Table H s) (p : Tile H) : tileVal D (revTile p) = (tileVal D p)ᴴ := by
  rcases p with _|⟨a,b⟩ <;> simp [tileVal,revTile]

theorem eval_tile (D : Table H s) (p : Tile H) :
    evaluate D (tileLeft p) * evaluate D (tileRight p) = tileVal D p := by
  rcases p with _|⟨a,b⟩
  · exact one_mul _
  · rfl

theorem eval_law (hd : Feasible F D) {a b c : Symbol H} (h : chart a b c) :
    evaluate D a * evaluate D b = evaluate D c := by
  rcases h with ⟨i,rfl,rfl,rfl⟩|⟨p,rfl,rfl,rfl⟩|⟨p,q,rfl,rfl,rfl⟩
  · exact (hd i).1.1
  · exact eval_tile _ _
  · exact congrArg (fun M => M * tileVal D q) (reverse_value D p)

end BoundaryDomains.Bounds.Capacity
