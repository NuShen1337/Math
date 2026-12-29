import Statement.Inverse.CostSwitching.SwitchCosts
import Theoretical.Inverse.FieldBalance.FieldCoordinates
import Theoretical.Foundations.Corners.CornerRead
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Restricting a strict table to a support in its original coefficient field -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

theorem field_restriction {E : Square d} {T : Table V d} (he : IsProjection E)
    (hE : Entries F E) (ht : Fits F G.Adj 0 T) (hs : ∀ v, E*T v = T v) :
    ∃ Z : Table V (E.rank*copies F), Fits F G.Adj 0 Z ∧
      totalRank Z = totalRank T * copies F := by
  obtain ⟨U,hU,_,hu⟩ := Compiler.basis_at_rank he hE rfl
  let Y : Table V (d*copies F) := fun i => amplify (copies F) (T i)
  have hy : Fits F G.Adj 0 Y := ht.amplified _
  have hi (i) : amplify (copies F) E * Y i = Y i := by
    unfold Y
    rw [← amplify_mul,hs]
  have hz (i) := corner_projection hu (hy.proj i) (hi i)
  refine ⟨fun i => Uᴴ*Y i*U,⟨fun i => (hz i).1,?_,?_⟩,?_⟩
  · exact fun i => (hU.star.mul (hy.coeff i)).mul hU
  · intro i j h
    have hz' := norm_le_zero_iff.mp (hy.edge _ _ h)
    rw [corner_identity hu (hi j),hz',Matrix.mul_zero,Matrix.zero_mul,norm_zero]
  rw [totalRank,totalRank,Finset.sum_mul]
  exact sum_congr rfl fun i _ => (hz i).2.trans (amplify_rank _ (ht.proj i))

theorem field_support_bound {E : Square d} {T : Table V d} (he : IsProjection E)
    (hE : Entries F E) (ht : Fits F G.Adj 0 T) (hs : ∀ v, E*T v = T v) :
    (totalRank T:ℝ) ≤ strict F G.Adj * E.rank := by
  obtain ⟨Z,hZ,hr⟩ := field_restriction he hE ht hs
  have h := rank_le_envelope hZ
  rw [hr,Nat.cast_mul,Nat.cast_mul,← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast copies_pos F)

end BoundaryDomains.Joint
