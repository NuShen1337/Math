import Theoretical.Foundations.FullWindow.RepairedProducts

/-! # The diagonal test against the additional singleton clique -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem corrected_diagonal (h : Fits F G.graph.Adj z L) (hr : Patched L N t)
    (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hz : 0 ≤ z) (hb : 0 < b) (ht : G.rejects x x a a) :
    pair (N x a) (L none) ≤ (d:ℝ)*((4*(b:ℝ)-3)*z)^2 := by
  have hd : ‖answers L x a * L none‖ ≤ z := h.edge _ _ (Arena.diagonal_edge ht)
  have hi : ‖L none-L none‖ ≤ 2*((b:ℝ)-1)*z := by
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hb))) hz
  exact raw_edge ((hr.row x).proj a) (h.proj none)
    ((changed_product (h.proj _) (h.proj none) (he x a) hi hd).trans_eq (by ring))

theorem diagonal_excess (h : Fits F G.graph.Adj z L) (hr : Patched L N t)
    (hf : Filled N M K) (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hz : 0 ≤ z) (hb : 0 < b) (ht : 0 < G.weight x x) (a : Fin n) :
    G.cost M x x a a - (pair (N x a) (1-L none) + pair (K x a) 1) ≤
      (d:ℝ)*((4*(b:ℝ)-3)*z)^2 := by
  have hp := (hr.row x).proj a
  have hq := (hf.output.clique x).proj a
  rw [Arena.cost]
  split
  · rename_i hf'
    have hh : (M x a * M x a).trace.re = pair (M x a) 1 := by
      rw [hq.idem,pair_as_trace hq,Matrix.mul_one]
    rw [hh,hf.add x a,Bounds.pair_comm,pair_add,Bounds.pair_comm _ (N x a),
      Bounds.pair_comm _ (K x a),pair_sub]
    linarith [corrected_diagonal h hr he hz hb (x := x) (a := a) ⟨ht,hf'⟩]
  · refine le_trans ?_ (show 0 ≤ (d:ℝ)*((4*(b:ℝ)-3)*z)^2 by positivity)
    exact sub_nonpos.mpr (add_nonneg (overlap_nonneg hp (complement (h.proj none)))
      (overlap_nonneg (hf.proj x a) (projection_one _)))

theorem wide_diagonal (h : Fits F G.graph.Adj z L) (hr : Patched L N t)
    (hf : Filled N M K) (hs : ∀ x, (s x).card ≤ b)
    (ho : ∀ x a, a ∉ s x → N x a = 0) (hm : ∀ x a, a ∉ s x → M x a = 0)
    (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hz : 0 ≤ z) (hb : 0 < b) (ht : 0 < G.weight x x) :
    (∑ a, ∑ c, G.cost M x x a c) ≤ missing L + (b:ℝ)^2*(4*b-3)^2*z^2*d := by
  have hzero (a) (ha : a ∉ s x) :
      G.cost M x x a a - (pair (N x a) (1-L none) + pair (K x a) 1) = 0 := by
    have hk := hf.add x a
    rw [hm x a ha,ho x a ha,zero_add] at hk
    simp [Arena.cost,hm x a ha,ho x a ha,← hk,pair]
  have hi := answer_sum (s x) _ hzero (hs x) (by positivity)
    (diagonal_excess h hr hf he hz hb ht)
  rw [sum_sub_distrib,sum_add_distrib,hf.leftover hr.row] at hi
  have hl := row_overlap (hr.row x) (complement (h.proj none))
  have hv := hr.anchor_missing (h.proj none) x
  have h₁ : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h₂ : (b:ℝ) ≤ (b:ℝ)^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (d:ℝ)*((4*(b:ℝ)-3)*z)^2 by positivity)
  rw [diagonal_sum hf.output]
  linarith

end BoundaryDomains.Saturation
