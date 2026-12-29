import Statement.Inverse.CommonKernel.GaugeMaps
import Theoretical.Inverse.CommonKernel.PathRecursion

/-! # Matrix units on the shared axes and composition of their maps -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.adjoint (i j : Location L) (A : Square d) :
    star (C.bridge i j A) = C.bridge j i (star A) := by
  simp only [bridge,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem Columns.compose (i j k : Location L) (A B : Square d) :
    C.bridge j k B * C.bridge i j A = C.bridge i k (B*A) := by
  simp only [bridge,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C.col j)ᴴ,C.norm,Matrix.one_mul]

theorem Columns.at_self (i : Location L) : C.bridge i i 1 = C.axis i := by
  rw [bridge,Matrix.mul_one,axis]

theorem Columns.to_axis (i : Location L) : C.transport i i = C.axis i :=
  C.at_self i

theorem Columns.reversed (i j : Location L) : star (C.transport i j) = C.transport j i := by
  rw [transport,adjoint,star_one,transport]

theorem Columns.then_transport (i j k : Location L) (A : Square d) :
    C.transport j k * C.bridge i j A = C.bridge i k A := by
  rw [transport,compose,Matrix.one_mul]

theorem Columns.first_transport (i j k : Location L) (A : Square d) :
    C.bridge j k A * C.transport i j = C.bridge i k A := by
  rw [transport,compose,Matrix.mul_one]

theorem Columns.between (i j : Location L) {A : Square d} (ha : A ∈ unitary (Square d)) :
    Between (C.axis i) (C.axis j) (C.bridge i j A) := by
  constructor
  · rw [adjoint,compose,ha.1,at_self]
  · rw [adjoint,compose,ha.2,at_self]
  · rw [← to_axis,first_transport]
  · rw [← to_axis,then_transport]

theorem Columns.maps (S : Wiring L) {X : Table V d} (hx : Feasible .complex X) :
    S.design.frame.Maps C.axis (C.reader X) := by
  constructor
  intro r
  rw [S.source,S.target]
  apply C.between
  rcases r with v|(_|(_|(_|t)))
  · exact original_mem hx v
  · exact one_mem _
  · exact one_mem _
  · exact one_mem _
  · exact original_mem hx (signal t)

end BoundaryDomains.Common
