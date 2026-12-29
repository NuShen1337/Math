import Theoretical.Inverse.MomentAverage.SlotPieces

/-! # The cyclic permutation of equal-trace pieces is inner -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem TraceGrid.shift_unitary [NeZero n] (D : TraceGrid τ n) (F : FiniteFactor τ) :
    ∃ W : R, W ∈ unitary R ∧
      ∀ i, W * D.piece i * star W = D.piece (i+1) := by
  choose V h1 h2 h3 h4 using fun i : Fin n => F.equal_slots (D.proj i) (D.proj (i+1))
    ((D.mass F _).trans (D.mass F _).symm)
  let W := ∑ i, V i
  have hP (i) : W * D.piece i = V i := by
    unfold W
    rw [sum_mul,sum_eq_single i]
    · exact h3 i
    · intro j _ h
      calc
        _ = V j * D.piece j * D.piece i := by rw [h3]
        _ = 0 := by rw [mul_assoc,D.ortho _ _ h,mul_zero]
    simp
  have hQ (i) : D.piece (i+1) * W = V i := by
    unfold W
    rw [mul_sum,sum_eq_single i]
    · exact h4 i
    · intro j _ h
      have hij : i+1 ≠ j+1 := fun e => h (add_right_cancel e.symm)
      calc
        _ = D.piece (i+1) * (D.piece (j+1) * V j) := by rw [h4]
        _ = 0 := by rw [← mul_assoc,D.ortho _ _ hij,zero_mul]
    simp
  have hs (i) : star (V i) = D.piece i * star W := by
    rw [← hP i,star_mul,(D.proj i).isSelfAdjoint.star_eq]
  have hr (i) : star (V i) = star W * D.piece (i+1) := by
    rw [← hQ i,star_mul,(D.proj (i+1)).isSelfAdjoint.star_eq]
  have hu : star W * W = 1 := by
    calc
      _ = ∑ i, star W * V i := by rw [← mul_sum]
      _ = ∑ i, D.piece i := by
        apply sum_congr rfl
        intro i _
        calc
          _ = star W * (D.piece (i+1) * V i) := by rw [h4]
          _ = D.piece i := by rw [← mul_assoc,← hr,h1]
      _ = 1 := D.total
  have hv : W * star W = 1 := by
    calc
      _ = ∑ i, V i * star W := by rw [← sum_mul]
      _ = ∑ i, D.piece (i+1) := by
        apply sum_congr rfl
        intro i _
        calc
          _ = V i * D.piece i * star W := by rw [h3]
          _ = D.piece (i+1) := by rw [mul_assoc,← hs,h2]
      _ = ∑ i, D.piece i := Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
      _ = 1 := D.total
  refine ⟨W,⟨hu,hv⟩,fun i => ?_⟩
  rw [hP,← hQ, mul_assoc,hv,mul_one]

end BoundaryDomains.Tracial
