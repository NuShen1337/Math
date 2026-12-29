import Theoretical.Bounds.Rotation.Plane

/-! # A rational recurrence for twice the axial coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem pulse_one (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0) :
    pulse (turn e w) e 1 = 2/(1+w ⬝ᵥ w)-1 := by
  rw [pulse,pow_one,turn,← mulVec_mulVec,mirror_reverse he,mulVec_neg,mirror_action]
  simp only [add_dotProduct,dotProduct_add,dotProduct_neg,dotProduct_sub,
    dotProduct_smul,dotProduct_comm w e,hw,he,smul_eq_mul,add_zero,zero_add,mul_one]
  ring

theorem trace_step (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0) :
    (turn e w)ᵀ *ᵥ e + (turn e w) *ᵥ e = (2*pulse (turn e w) e 1) • e := by
  obtain ⟨a,b,h⟩ := plane_power he hw 1
  have hh := coordinate_pair he hw h
  rw [show pulse (turn e w) e 1 = a from plane_value he hw h]
  rw [pow_one] at hh h
  rw [hh,h,two_mul,add_smul,neg_smul]
  abel

theorem trace_recursion (he : e ⬝ᵥ e = 1) (hw : e ⬝ᵥ w = 0) (n : ℕ) :
    pulse (turn e w) e (n+2) + pulse (turn e w) e n =
      2*pulse (turn e w) e 1 * pulse (turn e w) e (n+1) := by
  let A := turn e w
  have h (n : ℕ) : A^(n+1) *ᵥ e = A *ᵥ (A^n *ᵥ e) := by rw [mulVec_mulVec,pow_succ']
  change e ⬝ᵥ (A^(n+2) *ᵥ e) + e ⬝ᵥ (A^n *ᵥ e) =
    2*pulse A e 1 * (e ⬝ᵥ (A^(n+1) *ᵥ e))
  have heq : e ⬝ᵥ (A^n *ᵥ e) = (A *ᵥ e) ⬝ᵥ (A^(n+1) *ᵥ e) := by
    rw [h n,preserve (turn_orthogonal e w)]
  rw [h (n+1),transpose_pair,heq,← add_dotProduct]
  unfold A
  rw [trace_step he hw,smul_dotProduct,smul_eq_mul]

end BoundaryDomains.Bounds.Congruence
