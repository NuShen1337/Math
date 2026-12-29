import Theoretical.Foundations.FullWindow.RepairedProducts

/-! # The loss on a pair of distinct questions with at most b answers -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

theorem bounded_cross (h : Fits F G.graph.Adj z L) (hr : Patched L N t)
    (hs : ∀ x, (s x).card ≤ b) (ho : ∀ x a, a ∉ s x → N x a = 0)
    (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ c, G.cost N x y a c) ≤ (b:ℝ)^2*(4*b-3)^2*z^2*d := by
  let u := (d:ℝ)*((4*(b:ℝ)-3)*z)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hi (a : Fin n) : (∑ c, G.cost N x y a c) ≤ (b:ℝ)*u := by
    refine answer_sum (s y) _ ?_ (hs y) hu (corrected_cost h hr he hxy ht a)
    intro c hc
    simp only [Arena.cost,ho y c hc,Matrix.mul_zero,trace_zero,Complex.zero_re,ite_self]
  have hx (a : Fin n) (ha : a ∉ s x) : (∑ c, G.cost N x y a c) = 0 := by
    simp only [Arena.cost,ho x a ha,Matrix.zero_mul,trace_zero,Complex.zero_re,ite_self,sum_const_zero]
  refine (answer_sum (s x) _ hx (hs x) (by positivity) hi).trans_eq ?_
  unfold u
  ring

theorem wide_cross (h : Fits F G.graph.Adj z L) (hr : Patched L N t) (hf : Filled N M K)
    (hs : ∀ x, (s x).card ≤ b) (ho : ∀ x a, a ∉ s x → N x a = 0)
    (he : ∀ x a, ‖N x a-answers L x a‖ ≤ 2*((b:ℝ)-1)*z)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ c, G.cost M x y a c) ≤ missing L + (b:ℝ)^2*(4*b-3)^2*z^2*d := by
  refine (hf.pair_le hr.row G x y).trans ?_
  rw [add_assoc,add_comm]
  exact add_le_add (hr.two_missing (h.proj none) hxy) (bounded_cross h hr hs ho he hxy ht)

end BoundaryDomains.Saturation
