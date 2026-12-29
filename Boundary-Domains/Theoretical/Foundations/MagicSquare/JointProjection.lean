import Theoretical.Foundations.MagicSquare.SignFactors

/-! # Commuting spectral factors and conflicting eigenvalues -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {d : ℕ} {A B P Q : Square d} {a b : Bool}

theorem commute_select (h : Commute A B) (b : Bool) :
    Commute A (selectSign B b) := by
  have hs : Commute A (withSign b B) := by cases b; exact h; exact h.neg_right
  exact ((Commute.one_right A).add_right hs).smul_right _

theorem select_commute (h : Commute A B) (a b : Bool) :
    Commute (selectSign A a) (selectSign B b) :=
  commute_select (commute_select h.symm a).symm b

theorem projection_product (hp : IsProjection P) (hq : IsProjection Q) (h : Commute P Q) :
    IsProjection (P*Q) := by
  constructor
  · rw [conjTranspose_mul,hp.hermitian,hq.hermitian,h.eq]
  · rw [mul_assoc,← mul_assoc Q P,h.symm.eq,mul_assoc P Q,hq.idem,← mul_assoc,hp.idem]

theorem conflicting (hp : IsProjection P) (hs : Aᴴ = A) (hu : A*P = withSign a P)
    (hv : A*Q = withSign b Q) (hab : a ≠ b) : P*Q = 0 := by
  calc
    P*Q = (P * selectSign A a)*Q := by rw [right_accept hu hs hp.hermitian]
    _ = 0 := by rw [mul_assoc,rejects hv hab,mul_zero]

end BoundaryDomains.Magic
