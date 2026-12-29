import Theoretical.Inverse.Allocation.FillProjection
import Statement.Inverse.GraphMinimum.FiberRelation

/-! # Orthogonal pieces inside the projection at each vertex -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem allocate_range [Fintype W] {P : Square d} (hp : IsProjection P)
    (f : W → ℕ) (h : ∑ i, f i ≤ P.rank) :
    ∃ X : Table W d, (∀ i, IsProjection (X i) ∧ P*X i=X i ∧ (X i).rank=f i) ∧
      ∀ i j, i ≠ j → X i*X j=0 := by
  obtain ⟨X,hx,he⟩ := split_piece P hp f univ h
  exact ⟨X,fun i => hx i (mem_univ _),fun i j => he i (mem_univ i) j (mem_univ j)⟩

theorem subspace_bound {P Q A B : Square d} (hp : IsProjection P)
    (ha : IsProjection A) (hb : IsProjection B)
    (hl : P*A=A) (hr : Q*B=B) : ‖A*B‖ ≤ ‖P*Q‖ := by
  have he : A*(P*Q)*B=A*B := by
    rw [← Matrix.mul_assoc,hp.reverse ha hl,Matrix.mul_assoc,hr]
  rw [← he]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb.norm_le_one).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha.norm_le_one)))

end BoundaryDomains.Minimum
