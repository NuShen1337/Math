import Theoretical.Foundations.GameLoss.AnswerCompletion

/-! # A full family and the added subspaces at every question -/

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

theorem fill_partial (hr : ∀ x, Clique (N x)) (i : Fin n) :
    ∃ M K : Strategy m n d, Filled N M K := by
  let K : Strategy m n d := fun x a => if a = i then residual (N x) else 0
  have ht (x) : ∑ a, K x a = residual (N x) := by
    simp only [K,sum_ite_eq',mem_univ,ite_true]
  refine ⟨fun x a => N x a + K x a,K,⟨⟨fun x => assigned_clique (hr x) i,?_⟩,
    fun _ _ => rfl,?_,ht⟩⟩
  · intro x
    rw [sum_add_distrib,ht,residual,add_sub_cancel]
  · intro x a
    unfold K
    split
    · exact residual_projection (hr x)
    · exact projection_zero _

theorem Filled.leftover (hr : ∀ x, Clique (N x)) (hf : Filled N M K) (x : Fin m) :
    (∑ a, pair (K x a) 1) = vacancy (N x) := by
  simp only [Bounds.pair_comm _ 1,← pair_sum,hf.total]
  rw [Bounds.pair_comm,pair_unit (residual_projection (hr x))]
  rfl

theorem row_overlap {U : Table (Fin n) d} (hu : Clique U) (hp : IsProjection P) :
    (∑ a, pair (U a) P) ≤ P.rank := by
  simp only [Bounds.pair_comm _ P,← pair_sum]
  exact overlap_le hp hu.projection

end BoundaryDomains.Saturation
