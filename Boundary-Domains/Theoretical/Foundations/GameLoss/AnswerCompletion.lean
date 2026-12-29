import Theoretical.Foundations.GameLoss.VacancyRows

/-! # Assigning an unused subspace to a fixed answer -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

variable {U : Table (Fin n) d}

theorem residual_left (h : Clique U) (a : Fin n) : residual U * U a = 0 := by
  rw [residual,Matrix.sub_mul,Matrix.one_mul,h.left,sub_self]

theorem residual_right (h : Clique U) (a : Fin n) : U a * residual U = 0 := by
  have he := congrArg Matrix.conjTranspose (residual_left h a)
  rwa [conjTranspose_mul,(h.proj a).hermitian,(residual_projection h).hermitian,
    conjTranspose_zero] at he

theorem assigned_projection (h : Clique U) (a : Fin n) : IsProjection (U a+residual U) := by
  have hr := residual_projection h
  constructor
  · rw [conjTranspose_add,(h.proj _).hermitian,hr.hermitian]
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hr.idem,(h.proj _).idem,
      residual_left h,residual_right h,zero_add,add_zero]

theorem assigned_clique (h : Clique U) (i : Fin n) :
    Clique (fun a => U a + if a = i then residual U else 0) := by
  constructor
  · intro a
    split
    · exact assigned_projection h _
    · rw [add_zero]
      exact h.proj _
  · intro a b hab
    split <;> split
    · exact (hab (by subst a b; rfl)).elim
    · rw [add_zero,Matrix.add_mul,residual_left h,h.orth _ _ hab,add_zero]
    · rw [add_zero,Matrix.mul_add,residual_right h,h.orth _ _ hab,add_zero]
    · rw [add_zero,add_zero,h.orth _ _ hab]

end BoundaryDomains.Saturation
