import Theoretical.Foundations.GameLoss.CompleteOutput

/-! # Added blocks are charged through the two marginals -/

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

theorem Filled.first_charge (hr : ∀ x, Clique (N x)) (hf : Filled N M K)
    (x y : Fin m) : (∑ a, ∑ b, pair (K x a) (M y b)) = vacancy (N x) := by
  simp only [← pair_sum,hf.output.full]
  exact hf.leftover hr x

theorem Filled.second_charge (hr : ∀ x, Clique (N x)) (hf : Filled N M K)
    (x y : Fin m) : (∑ a, ∑ b, pair (N x a) (K y b)) ≤ vacancy (N y) := by
  simp only [← pair_sum,hf.total]
  exact row_overlap (hr x) (residual_projection (hr y))

theorem Filled.expansion (hf : Filled N M K) (x y : Fin m) (a b : Fin n) :
    pair (M x a) (M y b) = pair (N x a) (N y b) + pair (K x a) (M y b) +
      pair (N x a) (K y b) := by
  rw [hf.add x a,Bounds.pair_comm,pair_add,Bounds.pair_comm _ (N x a),
    Bounds.pair_comm _ (K x a)]
  rw [hf.add y b,pair_add]
  ring

end BoundaryDomains.Saturation
