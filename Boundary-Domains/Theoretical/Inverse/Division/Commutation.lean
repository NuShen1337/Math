import Theoretical.Inverse.Division.DivisionEval
import Theoretical.Inverse.Division.WeightedCount
import Mathlib.Tactic.NoncommRing

/-! # Counting the commutators of an arbitrary expression -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}

theorem crossing_adjoint (P U : Square d) (hu : U ∈ unitary (Square d)) (ht : 0 ≤ t) :
    badCount (Pᴴ*U - U*Pᴴ) t ≤ badCount (P*U - U*P) t := by
  have hU : U*Uᴴ = 1 := (Unitary.mem_iff.mp hu).2
  have h : Pᴴ*U - U*Pᴴ = U*(P*U-U*P)ᴴ*U := by
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.mul_sub,Matrix.sub_mul,
      ← Matrix.mul_assoc U Uᴴ,hU,Matrix.one_mul,Matrix.mul_assoc U _ U,Matrix.mul_assoc Pᴴ,
      (show Uᴴ * U = 1 from (Unitary.mem_iff.mp hu).1),Matrix.mul_one]
  have hn : ‖U‖ ≤ 1 := frame_contraction (Unitary.mem_iff.mp hu).1
  rw [h]
  exact (badCount_contract _ hn hn ht).trans_eq (badCount_adjoint _ ht)

variable [Fintype V] [DecidableEq V]

theorem expression_crossing (f : Expr V) (hx : Feasible F X)
    {U : Square d} (hu : U ∈ unitary (Square d)) (ht : 0 ≤ t) :
    badCount (eval X f * U - U * eval X f) (lengthWeight f * t) ≤
      ∑ i, occurrence i f * badCount (X i * U - U * X i) t := by
  induction f with
  | var i => simp [eval,lengthWeight,occurrence]
  | const q =>
    simp [eval,lengthWeight,occurrence,badCount_at_zero]
  | add f g hf hg =>
    have he : (eval X f + eval X g)*U - U*(eval X f + eval X g) =
        (eval X f*U - U*eval X f) + (eval X g*U - U*eval X g) := by noncomm_ring
    rw [eval,he,lengthWeight,add_mul]
    simp only [occurrence,Nat.add_mul,Finset.sum_add_distrib]
    exact (badCount_add _ _ (mul_nonneg (length_nonneg f) ht)
      (mul_nonneg (length_nonneg g) ht)).trans (Nat.add_le_add hf hg)
  | mul f g hf hg =>
    have he : (eval X f * eval X g)*U - U*(eval X f * eval X g) =
        eval X f*(eval X g*U - U*eval X g) + (eval X f*U - U*eval X f)*eval X g := by
      noncomm_ring
    rw [eval,he,lengthWeight,add_mul]
    simp only [occurrence,Nat.add_mul,Finset.sum_add_distrib]
    rw [mul_assoc (weight f),mul_right_comm (lengthWeight f),Nat.add_comm]
    have h₁ := mul_nonneg (length_nonneg f) ht
    have h₂ := mul_nonneg (length_nonneg g) ht
    exact (badCount_add _ _ (mul_nonneg (weight_nonneg f) h₂)
      (mul_nonneg h₁ (weight_nonneg g))).trans (Nat.add_le_add
        ((badCount_left (eval_bound hx f) _ h₂).trans hg)
        ((badCount_right _ (eval_bound hx g) h₁).trans hf))
  | adj f hf =>
    simp only [eval,lengthWeight,occurrence]
    exact (crossing_adjoint _ _ hu (mul_nonneg (length_nonneg f) ht)).trans hf

end BoundaryDomains.Program
