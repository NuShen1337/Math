import Statement.Inverse.GraphMinimum.FiberRelation

/-! # Reading the second slot coordinate by transposing the table -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem swapped {P : Table (V × W) d} (hp : Fits .complex (along H V) z P) :
    Fits .complex (fiber H V) z (fun p => P p.swap) := by
  refine ⟨fun v => hp.proj _,fun _ _ _ => trivial,?_⟩
  intro i j h
  exact hp.edge _ _ h

theorem swap_score [Fintype V] [Fintype W] (P : Table (V × W) d) :
    score (fun p : W × V => P p.swap) = score P := by
  unfold score totalRank
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  rfl

end BoundaryDomains.Minimum
