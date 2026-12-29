import Theoretical.Inverse.KernelDecision.PathInputs

/-! # Equality of a path system and every prefix of its word -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem check_path (c : Packet) (x : Assignment) (d i a : ℕ) :
    0 ≤ (pathEq c d i a).evaluate x ∧ ((pathEq c d i a).evaluate x = 0 ↔
      ∀ t ≤ depth c, mat x d (wire i a t) =
        wordValue (unpack x d c) (prefixWord c i a t) * mat x d witness) := by
  have hb := entries_zero x d (wire i a 0) witness
  have ht := total_zero (n:=depth c)
    (f:=fun t => entries d (wire i a (t+1)) (times d (gate c i a t) (wire i a t)))
    (P:=fun t => mat x d (wire i a (t.val+1)) = mat x d (times d (gate c i a t) (wire i a t)))
    fun _ => entries_zero _ _ _ _
  refine ⟨(plus_zero hb.1 ht.1).1,(plus_zero hb.1 ht.1).2.trans ?_⟩
  rw [hb.2,ht.2]
  constructor
  · rintro ⟨h,h'⟩ t hle
    induction t with
    | zero => simpa [prefixWord,wordValue] using h
    | succ t ih =>
      have he := h' ⟨t,hle⟩
      rw [he,times_eval,step_matrix,ih (Nat.le_of_succ_le hle),Matrix.mul_assoc]
  · intro h
    refine ⟨by simpa [prefixWord,wordValue] using h 0 (Nat.zero_le _),?_⟩
    intro t
    rw [times_eval,h _ t.isLt,h _ t.isLt.le,step_matrix,Matrix.mul_assoc]

theorem scalar_value (x : Assignment) (q : ℚ) :
    FiniteTest.join (.const q,.const 0) x = (q:ℂ) := by
  apply Complex.ext <;> simp [FiniteTest.join, Term.evaluate]

theorem row_value (c : Packet) (x : Assignment) (d i : ℕ)
    (h : ∀ a : Fin (width c), ∀ t ≤ depth c, mat x d (wire i a t) =
      wordValue (unpack x d c) (prefixWord c i a t) * mat x d witness) :
    mat x d (rowExpr c i) = residual c (unpack x d c) i * mat x d witness := by
  have he : mat x d (rowExpr c i) =
      ∑ a : Fin (width c), (coeff c i a:ℂ) • mat x d (wire i a (depth c)) := by
    ext r s
    simp only [mat,rowExpr,of_apply,csum_value,prod_value,scalar_value,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [he,residual,Finset.sum_mul]
  exact sum_congr rfl fun a _ => by rw [h a _ le_rfl,Matrix.smul_mul]

theorem check_row (c : Packet) (x : Assignment) (d i : ℕ) :
    0 ≤ (rowEq c d i).evaluate x ∧ ((rowEq c d i).evaluate x = 0 ↔
      (∀ a : Fin (width c), ∀ t ≤ depth c, mat x d (wire i a t) =
        wordValue (unpack x d c) (prefixWord c i a t) * mat x d witness) ∧
        residual c (unpack x d c) i * mat x d witness = 0) := by
  have hp := total_zero (n:=width c) (f:=pathEq c d i)
    (P:=fun a => ∀ t ≤ depth c, mat x d (wire i a t) =
      wordValue (unpack x d c) (prefixWord c i a t) * mat x d witness)
    fun a => check_path c x d i a
  have he := entries_zero x d (rowExpr c i) (target 0)
  refine ⟨(plus_zero hp.1 he.1).1,(plus_zero hp.1 he.1).2.trans ?_⟩
  rw [hp.2,he.2,mat_zero]
  exact and_congr_right fun h => by rw [row_value _ _ _ _ h]

end BoundaryDomains.KernelDecision
