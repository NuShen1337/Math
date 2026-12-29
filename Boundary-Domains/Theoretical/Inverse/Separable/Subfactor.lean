import Theoretical.Inverse.Separable.CenterTest
import Theoretical.Inverse.TraceRange.TraceSmall
import Theoretical.Inverse.Separable.CompleteSubset
import Theoretical.Inverse.Separable.BallDensity

/-! # The trace closure of the core is a separable finite factor -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R] [StarModule ℂ R] {B : StarSubalgebra ℂ R}

theorem factor_subset (F : FiniteFactor τ) (H : TraceCore τ S)
    (hb : ∀ X : R, X ∈ B ↔ Nearby τ S X) (ht : TraceDense τ S) :
    FiniteFactor (fun Z : B => τ Z.val) ∧ TwoSeparable (fun Z : B => τ Z.val) := by
  refine ⟨⟨fun z => Subtype.ext (F.scalarStar z),F.normalized,
    fun X Y => F.additive X.val Y.val,fun z X => F.linear z X.val,
    fun X => F.adjoint X.val,fun X Y => F.cyclic X.val Y.val,
    fun X => F.nonneg X.val,?_,?_,complete_subset F H hb,?_,?_⟩,separable_subset F H hb⟩
  · intro X
    exact (F.faithful X.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · intro X
    obtain ⟨c,hc⟩ := F.boundedLeft X.val
    exact ⟨c,fun Y => hc Y.val⟩
  · intro X hx
    apply Subtype.ext
    apply transfer_center F H ((hb _).mp X.property)
    intro Z hz
    exact congrArg Subtype.val (hx ⟨Z,(hb Z).mpr (nearby_self F hz)⟩)
  · apply small_from_range
    intro x hx hu
    obtain ⟨P,hp,ha,hi,he⟩ := ht x hx hu
    exact ⟨⟨P,(hb _).mpr hp⟩,Subtype.ext ha,Subtype.ext hi,he⟩

end BoundaryDomains.Tracial
