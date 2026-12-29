import Theoretical.Foundations.FullWindow.FullRows
import Theoretical.Foundations.GameLoss.TotalLoss

/-! # The forbidden products before completing the measurements -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem changed_product (ha : IsProjection A) (hq : IsProjection Q)
    (hp : ‖P-A‖ ≤ t) (hb : ‖Q-B‖ ≤ t) (hz : ‖A*B‖ ≤ z) :
    ‖P*Q‖ ≤ t+t+z := by
  have he : P*Q = (P-A)*Q + A*(Q-B) + A*B := by rw [Matrix.sub_mul,Matrix.mul_sub]; abel
  have hx := (norm_mul_le (P-A) Q).trans
    (mul_le_of_le_one_right (norm_nonneg _) hq.norm_le_one)
  have hy := (norm_mul_le A (Q-B)).trans
    (mul_le_of_le_one_left (norm_nonneg _) ha.norm_le_one)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hx.trans hp) (hy.trans hb))) hz)

theorem corrected_product (h : Fits F G.graph.Adj z L) (hr : Patched L N t)
    (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hxy : x ≠ y) (ht : G.rejects x y a c) :
    ‖N x a*N y c‖ ≤ (4*(b:ℝ)-3)*z := by
  have hd : ‖answers L x a * answers L y c‖ ≤ z :=
    h.edge _ _ (Arena.cross_edge hxy ht)
  exact (changed_product (h.proj _) ((hr.row y).proj c)
    (he x a) (he y c) hd).trans_eq (by ring)

theorem corrected_cost (h : Fits F G.graph.Adj z L) (hr : Patched L N t)
    (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) (a c : Fin n) :
    G.cost N x y a c ≤ (d:ℝ)*((4*(b:ℝ)-3)*z)^2 := by
  rw [Arena.cost]
  split
  · rename_i hf
    rw [← pair_as_trace ((hr.row x).proj a)]
    exact raw_edge ((hr.row x).proj a) ((hr.row y).proj c)
      (corrected_product h hr he hxy ⟨ht,hf⟩)
  · positivity

theorem answer_sum (U : Finset (Fin n)) (f : Fin n → ℝ) (ho : ∀ a ∉ U, f a = 0)
    (hc : U.card ≤ b) (ht : 0 ≤ t) (hf : ∀ a, f a ≤ t) :
    ∑ a, f a ≤ (b:ℝ)*t := by
  rw [← sum_subset (subset_univ U) (fun a _ ha => ho a ha)]
  refine (sum_le_sum fun a _ => hf a).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht

end BoundaryDomains.Saturation
