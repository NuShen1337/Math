import Theoretical.Inverse.Switches.SwitchInputs
import Theoretical.Inverse.Orders.Cover

/-! # Propagation of a commutator rank budget through arbitrary adjoint expressions -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable {m : ℕ} {C D : Square m} {Z : Block ℂ d m}

theorem intertwine_add (A B : Square d) (C D : Square m) (Z : Block ℂ d m) :
    ((A+B)*Z-Z*(C+D)).rank ≤ (A*Z-Z*C).rank + (B*Z-Z*D).rank := by
  rw [Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
  exact rank_add_bound _ _

theorem intertwine_mul (A B : Square d) (C D : Square m) (Z : Block ℂ d m) :
    ((A*B)*Z-Z*(C*D)).rank ≤ (A*Z-Z*C).rank + (B*Z-Z*D).rank := by
  have he : A*B*Z-Z*(C*D) = (A*Z-Z*C)*D + A*(B*Z-Z*D) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rw [he]
  exact (rank_add_bound _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

variable [Fintype V] [DecidableEq V]

theorem intertwine_expr (X : Table V d) (U : Table V m) (Z : Block ℂ d m)
    (hx : ∀ i, X i ∈ unitary (Square d)) (hu : ∀ i, U i ∈ unitary (Square m))
    (c : V → ℕ) (hc : ∀ i, (X i * Z - Z * U i).rank ≤ c i) (f : Expr V) :
    (eval X f * Z - Z * eval U f).rank ≤ ∑ i, occurrence i f * c i ∧
    ((eval X f)ᴴ * Z - Z * (eval U f)ᴴ).rank ≤ ∑ i, occurrence i f * c i := by
  induction f with
  | var i =>
    simp only [eval,occurrence,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true]
    exact ⟨hc i,(inverse_letter_rank (X i) _ (U i) _ Z (hx i).1 (hu i).2).trans (hc i)⟩
  | const q =>
    simp [eval,occurrence]
  | add f g hf hg =>
    simp only [eval,occurrence,conjTranspose_add,add_mul,sum_add_distrib]
    exact ⟨(intertwine_add _ _ _ _ _).trans (Nat.add_le_add hf.1 hg.1),
      (intertwine_add _ _ _ _ _).trans (Nat.add_le_add hf.2 hg.2)⟩
  | mul f g hf hg =>
    simp only [eval,occurrence,conjTranspose_mul,add_mul,sum_add_distrib]
    exact ⟨(intertwine_mul _ _ _ _ _).trans (Nat.add_le_add hf.1 hg.1),
      (intertwine_mul _ _ _ _ _).trans ((Nat.add_le_add hg.2 hf.2).trans_eq (add_comm _ _))⟩
  | adj f hf =>
    simp only [eval,conjTranspose_conjTranspose,occurrence]
    exact hf.symm

end BoundaryDomains.Program
