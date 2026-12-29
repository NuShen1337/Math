import Theoretical.Inverse.MatrixDimension.MatrixModel
import Statement.Inverse.Payment.PayData
import Theoretical.Inverse.Dimension.DimensionLaw
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Every coefficient field is closed under right support -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {D : Scale (Square d)}

theorem support_entries (D : Scale (Square d)) (h : Entries F A) :
    Entries F (D.rs A) := by
  obtain ⟨P,L,hp,hP,_,ha,hb,_⟩ := Factor.range_matrix (F:=F) h.star
  have ht := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian] at ht
  have hu := D.rs_le ht
  have hv := congrArg Matrix.conjTranspose (D.fixed A)
  rw [conjTranspose_mul,(matrix_proj.mp (D.proj _)).hermitian] at hv
  have hs : D.rs A * P=P := by rw [← hb,← Matrix.mul_assoc,hv]
  rw [hu.symm.trans hs]
  exact hP

theorem entry_subring (D : Scale (Square d)) (F : Coeff) :
    ∃ L : Subring (Square d), Closed D L ∧ ∀ A, A ∈ L ↔ Entries F A := by
  let L : Subring (Square d) := {
    carrier := {A | Entries F A}
    zero_mem' := Entries.zero _
    one_mem' := Entries.one _
    add_mem' := fun a b => Entries.add a b
    mul_mem' := fun a b => Entries.mul a b
    neg_mem' := fun a => Entries.neg a }
  exact ⟨L,⟨fun _ h => support_entries D (F:=F) h⟩,fun _ => Iff.rfl⟩

end BoundaryDomains.Payment
