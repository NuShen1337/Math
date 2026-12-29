import Theoretical.Bounds.CongruenceSeries.TupleMap

/-! # A closed lower bound for the trace energy -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem defect_continuous [Fintype V] (G : V → V → Prop) :
    Continuous (fun f : Letter V b k → Mat s => defect G (cells (signs f))) := by
  apply Continuous.add
  · exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun l _ =>
      (residue_continuous a l).matrix_conjTranspose.mul (residue_continuous a l)
  · exact continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
      (cross_continuous e i j).matrix_conjTranspose.mul (cross_continuous e i j)

theorem energy_continuous [Fintype V] (G : V → V → Prop) :
    Continuous (fun f : Letter V b k → Mat s => hsSquare (defect G (cells (signs f)))) := by
  have h := defect_continuous (s := s) (b := b) (k := k) G
  exact (Complex.continuous_re.comp (h.matrix_conjTranspose.mul h).matrix_trace).div_const _

end BoundaryDomains.Bounds.Capacity
