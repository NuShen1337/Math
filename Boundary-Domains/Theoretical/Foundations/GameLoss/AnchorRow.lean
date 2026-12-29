import Theoretical.Foundations.GameLoss.AnchorEntry
import Theoretical.Foundations.GameLoss.VacancyBounds

/-! # The diagonal test costs at most the two vacancies and one row correction -/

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

theorem diagonal_sum (hM : Measurement M) (G : Arena m n) (x : Fin m) :
    (∑ a, ∑ b, G.cost M x x a b) = ∑ a, G.cost M x x a a := by
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single a]
  · intro b _ hb
    simp only [Arena.cost,(hM.clique x).orth a b hb.symm,trace_zero,Complex.zero_re,ite_self]
  · simp

theorem anchor_row (h : Fits F G.graph.Adj z L) (hr : Patched L N z) (hf : Filled N M K)
    (ht : 0 < G.weight x x) :
    (∑ a, ∑ b, G.cost M x x a b) ≤ missing L + 27*(n:ℝ)*z^2*d := by
  rw [diagonal_sum hf.output]
  have hm := sum_le_sum (s := univ) fun a _ => anchor_entry h hr hf ht a
  simp only [sum_add_distrib,← mul_sum,hf.leftover hr.row,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hm
  have hl := row_overlap (hr.row x) (complement (h.proj none))
  have hv := hr.anchor_missing (h.proj none) x
  linarith [hr.row_cost x]

end BoundaryDomains.Saturation
