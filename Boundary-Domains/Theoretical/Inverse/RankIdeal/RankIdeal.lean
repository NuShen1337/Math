import Theoretical.Inverse.RankIdeal.Pointwise

/-! # The two-sided ideal and its quotient ring -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def Tower.ideal (D : Tower) : Ideal D.Rows where
  carrier := {A | D.null A}
  zero_mem' := D.null_zero
  add_mem' := fun ha hb => Tower.null.add ha hb
  smul_mem' := fun B _ ha => Tower.null.left ha B

instance rankTwoSided (D : Tower) : (D.ideal).IsTwoSided :=
  ⟨fun B ha => Tower.null.right ha B⟩

abbrev Tower.Space (D : Tower) := D.Rows ⧸ D.ideal

def Tower.reduce (D : Tower) : D.Rows →+* D.Space :=
  Ideal.Quotient.mk D.ideal

variable {D : Tower}

theorem reduce_eq (D : Tower) (A B : D.Rows) :
    D.reduce A = D.reduce B ↔ D.null (A-B) := by
  exact Ideal.Quotient.eq

theorem reduce_zero (D : Tower) (A : D.Rows) :
    D.reduce A = 0 ↔ D.null A := by
  exact Ideal.Quotient.eq_zero_iff_mem

theorem reduce_out (D : Tower) (X : D.Space) : D.reduce (Quotient.out X) = X := by
  exact Ideal.Quotient.mk_out X

theorem reduce_onto (D : Tower) : Function.Surjective D.reduce := by
  exact fun X => ⟨_,reduce_out D X⟩

end BoundaryDomains.RankRing
