import Statement.Inverse.StackClock.NewStackData
import Theoretical.Inverse.Neutral.ClockForm
import Theoretical.Inverse.LayerPrice.AmplifyUnit

/-! # Addition, scaling, and coefficients of four equal blocks -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Clock Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k m : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A B C E X Y Z U : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem qadd :
    quad A B C E + quad X Y Z U = quad (A+X) (B+Y) (C+Z) (E+U) := by
  ext i j
  simp only [quad,reindex_apply,Matrix.add_apply,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

theorem qsmul (x : ℂ) :
    x • quad A B C E = quad (x • A) (x • B) (x • C) (x • E) := by
  ext i j
  simp only [quad,reindex_apply,Matrix.smul_apply,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

theorem qzero (d : ℕ) : quad (0 : Square d) 0 0 0=0 :=
  map_zero diagonalPair

theorem quad_field (ha : Entries F A) (hb : Entries F B) (hc : Entries F C) (he : Entries F E) :
    Entries F (quad A B C E) := by
  intro i j
  simp only [quad,reindex_apply,submatrix_apply]
  rcases finSumFinEquiv.symm i with i|i <;> rcases finSumFinEquiv.symm j with j|j
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact he _ _

theorem InBox.pair (ha : InBox F A) (hb : InBox F B) : InBox F (diagonalPair (A,B)) :=
  ⟨quad_field ha.field (Entries.zero _) (Entries.zero _) hb.field,
   (NonUnitalStarAlgHom.norm_apply_le diagonalPair _).trans (max_le ha.small hb.small)⟩

end BoundaryDomains.Controller
