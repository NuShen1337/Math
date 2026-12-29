import Theoretical.Foundations.GameLoss.PairVacancy

/-! # The cost of completing two partial measurements -/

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

theorem Filled.term_le (hr : ∀ x, Clique (N x)) (hf : Filled N M K)
    (G : Arena m n) (x y : Fin m) (a b : Fin n) :
    G.cost M x y a b ≤ G.cost N x y a b + pair (K x a) (M y b) + pair (N x a) (K y b) := by
  rw [Arena.cost,Arena.cost]
  split
  · rw [← pair_as_trace ((hf.output.clique x).proj a),← pair_as_trace ((hr x).proj a),
      hf.expansion]
  · have hl := overlap_nonneg (hf.proj x a) ((hf.output.clique y).proj b)
    have ht := overlap_nonneg ((hr x).proj a) (hf.proj y b)
    exact add_nonneg (add_nonneg le_rfl hl) ht

theorem Filled.pair_le (hr : ∀ x, Clique (N x)) (hf : Filled N M K)
    (G : Arena m n) (x y : Fin m) :
    (∑ a, ∑ b, G.cost M x y a b) ≤
      (∑ a, ∑ b, G.cost N x y a b) + vacancy (N x) + vacancy (N y) := by
  have h := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => hf.term_le hr G x y a b
  simp only [sum_add_distrib,hf.first_charge hr] at h
  exact h.trans (add_le_add (le_refl _) (hf.second_charge hr x y))

end BoundaryDomains.Saturation
