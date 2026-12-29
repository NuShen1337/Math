import Paper.Bounds.CongruenceSeries.ApproxLetters
import Paper.Bounds.EdgeCapacity.RealizeLocal

/-! # Lower bounds over the local ring extend to real assignments -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem transfer_mass [Fintype V] (h : Setup G b k n t) (hp : p.Prime)
    (hk : 0 < k) (hs : 0 < s)
    (hc : ∀ d (P : Square d), Measured F G b k n t p P → y ≤ mass P)
    {Z : Cells V b k s} (hz : Admissible .real Z) :
    y ≤ hsSquare (defect G Z) / ((t+2 : ℝ)*k^2) := by
  refine local_energy G hp hk hs _ y ?_ hz
  intro W hw he
  obtain ⟨d,P,ha,hc'⟩ := realize_local F h hk (by omega) hw he
  rw [← hc']
  exact hc d P ha

end BoundaryDomains.Bounds.Capacity
