import Statement.Bounds.Letters.MomentData
import Theoretical.Bounds.Letters.UnitFields

/-! # Recovering the independent letters of a block assignment -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

theorem half_pair (X Y : Square s) : (2 : ℂ)⁻¹ • (X+Y) + (2 : ℂ)⁻¹ • (X+Y) = X+Y := by
  rw [← add_smul,show (2 : ℂ)⁻¹+2⁻¹=1 by norm_num,one_smul]

theorem choose_letters {Z : Cells V b k s} (h : Admissible F Z) :
    ∃ D : Table (Letter V b k) s, Feasible F D ∧ cells D = Z := by
  choose U W hu hw he using h
  let D : Table (Letter V b k) s := fun p =>
    if p.2.2 then (W p.1 p.2.1).val else (U p.1 p.2.1).val
  refine ⟨D,?_,?_⟩
  · rintro ⟨i,j,_|_⟩
    · exact ⟨(U i j).property,hu i j⟩
    · exact ⟨(W i j).property,hw i j⟩
  · funext i j
    change (2 : ℂ)⁻¹ • ((U i j).val + (W i j).val) = Z i j
    rw [← he,smul_add,← add_smul,show (2 : ℂ)⁻¹+2⁻¹=1 by norm_num,one_smul]

theorem cells_admissible {D : Table (Letter V b k) s} (h : Feasible F D) :
    Admissible F (cells D) := by
  exact fun i j => ⟨⟨D (i,j,false),(h _).1⟩,⟨D (i,j,true),(h _).1⟩,
    (h _).2,(h _).2,half_pair _ _⟩

theorem cells_entries {D : Table (Letter V b k) s} (h : Feasible F D)
    (i : V) (j : Slot b k) : Entries F (cells D i j) := by
  have ht : Entries F (D (i,j,false)) := (h _).2
  refine (ht.add (h _).2).smul (Coeff.inv ?_)
  simpa using F.rational_scalar 2

end BoundaryDomains.Bounds.Capacity
