import Statement.Bounds.KernelPacking.PackingData
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Field closure for the defect and the row covariance -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem field_sum [Fintype I] {C : I → Square s} (h : ∀ i, Entries F (C i)) :
    Entries F (∑ i, C i) := by
  exact Entries.sum univ (fun i _ => h i)

theorem field_defect [Fintype V] {Z : Cells V b k s} (h : ∀ v i, Entries F (Z v i)) :
    Entries F (defect G Z) := by
  have hR (i j : Fin k) : Entries F (residue Z i j) := by
    apply Entries.sub
    · exact field_sum fun v => field_sum fun l => ((h v _).star).mul (h v _)
    · split
      · exact Entries.one F
      · exact Entries.zero F
  have hC (e : Edge G) (i j : Slot b k) : Entries F (cross Z e i j) :=
    (h _ _).star.mul (h _ _)
  exact (field_sum fun i => field_sum fun j => (hR i j).star.mul (hR i j)).add
    (field_sum fun e => field_sum fun i => field_sum fun j =>
      (hC e i j).star.mul (hC e i j))

theorem field_spread [Fintype I] {C : I → Square s} (h : ∀ i, Entries F (C i)) :
    Entries F (spread C) := by
  exact field_sum fun i => (h i).mul (h i).star

end BoundaryDomains.Bounds.Capacity
