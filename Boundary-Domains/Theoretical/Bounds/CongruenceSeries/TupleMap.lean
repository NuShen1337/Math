import Statement.Bounds.CongruenceSeries.IntegralData

/-! # Continuous dependence of the cells and their quadratic tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem signs_continuous (i : Letter V b k) :
    Continuous (fun f : Letter V b k → Mat s => signs f i) := by
  have h : Continuous (fun f : Letter V b k → Mat s => embedReal (f i)) :=
    (continuous_apply i).matrix_map Complex.continuous_ofReal
  unfold signs
  exact h.neg.if_const _ h

theorem cells_continuous (i : V) (j : Slot b k) :
    Continuous (fun f : Letter V b k → Mat s => cells (signs f) i j) := by
  exact ((signs_continuous (s := s) (i,j,false)).add (signs_continuous (i,j,true))).const_smul
    ((2 : ℂ)⁻¹)

theorem residue_continuous [Fintype V] (a l : Fin k) :
    Continuous (fun f : Letter V b k → Mat s => residue (cells (signs f)) a l) := by
  refine Continuous.sub ?_ continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (cells_continuous i (j,a)).matrix_conjTranspose.mul (cells_continuous i (j,l))

theorem cross_continuous (e : Edge G) (i j : Slot b k) :
    Continuous (fun f : Letter V b k → Mat s => cross (cells (signs f)) e i j) := by
  exact (cells_continuous e.val.1 i).matrix_conjTranspose.mul (cells_continuous e.val.2 j)

end BoundaryDomains.Bounds.Capacity
