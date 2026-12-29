import Theoretical.Bounds.Placement.LiftMask
import Paper.Bounds.Calibration.CalibratedWrite
import Theoretical.Bounds.EdgeCapacity.RepeatedValue
import Statement.Bounds.EdgeCapacity.ReadingData

/-! # Completing the graph preserves a prescribed pair of visible projections -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem realize_pair [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s}
    {X : Table L s} (ht : Fintype.card J = t) (hj : 2 ≤ t) (hd : 0 < d)
    (hz : Box F Z) (hx : Action F S X) (hu : flat t (leftCol S Z X) = P)
    (hv : flat (t+1) (rightCol S Z X) = Q) (hc : coordinate P) (hf : Entries .rational Q)
    (he : localized p (compress t k P Q)) :
    Visible F S p t k (amplify (Factor.copies F) (compress t k P Q)) := by
  subst t
  obtain ⟨T,hT,h₁,h₂⟩ := calibrated_write hz hx hj
  rw [hu] at h₁
  rw [hv] at h₂
  refine ⟨Nat.mul_pos hd (Factor.copies_pos F),lift_local _ he,T,hT,?_,?_,?_⟩
  · rw [h₁];exact lift_coordinate _ hc
  · rw [h₂]
    exact Compiler.amplified_entries hf _
  · rw [h₁,h₂,compress_repeat]

end BoundaryDomains.Bounds.Capacity
