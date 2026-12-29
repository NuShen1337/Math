import Theoretical.Bounds.CongruenceSeries.PositiveDet

/-! # A common special orthogonal order for the signed tuple -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem signed_lift (hm : Entries .real M) (hu : M ∈ unitary (Square s)) (e : Bool) :
    ∃ A : Mat (s*6), rotation A ∧
      (if e then -embedReal A else embedReal A) = amplify 6 M := by
  cases e
  · exact six_rotation hm hu
  · obtain ⟨A,ha,he⟩ := six_rotation hm.neg (negative_unit hu)
    exact ⟨A,ha,by simp [he]⟩

theorem rotation_tuple {D : Table (Letter V b k) s} (hu : Feasible .real D) :
    ∃ f : Letter V b k → Mat (s*6), (∀ i, rotation (f i)) ∧
      signs f = fun i => amplify 6 (D i) := by
  choose f h he using fun i => signed_lift (M := D i) (hu i).2 (hu i).1 i.2.2
  exact ⟨f,h,funext he⟩

end BoundaryDomains.Bounds.Capacity
