import Theoretical.Inverse.Separable.CorePoints

/-! # Successive approximation of the two factors of a product -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem nearby_mul (F : FiniteFactor τ) (H : TraceCore τ S)
    (hx : Nearby τ S X) (hy : Nearby τ S Y) : Nearby τ S (X*Y) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := F.mul_cont Y (half_pos hε)
  obtain ⟨A,ha,hx'⟩ := hx _ hδ
  obtain ⟨η,hη,he⟩ := F.mul_cont A (half_pos hε)
  obtain ⟨B,hb,hy'⟩ := hy _ hη
  refine ⟨A*B,H.mul _ ha _ hb,?_⟩
  apply (F.through _ (A*Y) _).trans_lt
  rw [← sub_mul,← mul_sub]
  exact (add_lt_add (hd _ hx').2 (he _ hy').1).trans_eq (add_halves _)

theorem closed_algebra [StarModule ℂ R] (F : FiniteFactor τ) (H : TraceCore τ S)
    (hd : ScalarDense τ S) :
    ∃ B : StarSubalgebra ℂ R, ∀ X : R, X ∈ B ↔ Nearby τ S X := by
  exact ⟨{ carrier := {X | Nearby τ S X}
           mul_mem' := fun hx hy => nearby_mul F H hx hy
           add_mem' := fun hx hy => nearby_add F H hx hy
           algebraMap_mem' := hd
           star_mem' := fun hx => nearby_star F H hx },fun _ => Iff.rfl⟩

end BoundaryDomains.Tracial
