import Statement.Bounds.EdgeValue.TailData
import Theoretical.Bounds.LocalRing.PrimeBase

/-! # A subring realization of the localized coefficients -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem local_subring (p : ℕ) :
    ∃ R : Subring ℂ, ∀ z : ℂ, z ∈ R ↔ ∃ x : ℝ, localAt p x ∧ z = x := by
  let R : Subring ℂ := {
    carrier := {z | ∃ x : ℝ, localAt p x ∧ z = x}
    zero_mem' := ⟨0,local_zero p,by simp⟩
    one_mem' := ⟨1,local_one p,by simp⟩
    neg_mem' := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨-x,hx.neg,by simp⟩
    add_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,hx.add hy,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x*y,hx.mul hy,by simp⟩ }
  exact ⟨R,fun _ => Iff.rfl⟩

theorem local_charpoly (R : Subring ℂ) (hp : ∀ i j, P i j ∈ R) (m : ℕ) :
    P.charpoly.coeff m ∈ R := by
  let M : Matrix (Fin d) (Fin d) R := Matrix.of fun i j => ⟨P i j,hp i j⟩
  have he : M.map R.subtype = P := by ext i j; rfl
  have h : R.subtype (M.charpoly.coeff m) = P.charpoly.coeff m := by
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,he]
  rw [← h]
  exact (M.charpoly.coeff m).property

end BoundaryDomains.Bounds.Capacity
