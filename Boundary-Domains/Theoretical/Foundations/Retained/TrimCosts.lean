import Theoretical.Foundations.Retained.TrimRepair

/-! # Quadratic loss paid for by the two actual row sizes -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem cost_restricted (G : Arena m n)
    (ho : ∀ x a, a ∉ G.allowed x → N x a = 0) (x y : Fin m) :
    (∑ a, ∑ c, G.cost N x y a c) =
      ∑ a ∈ G.allowed x, ∑ c ∈ G.allowed y, G.cost N x y a c := by
  symm
  refine Eq.trans (sum_congr rfl (g := fun a => ∑ c, G.cost N x y a c) ?_) ?_
  · intro a _
    exact sum_subset (subset_univ _) (fun c _ hc => by simp [Arena.cost,ho y c hc])
  · exact sum_subset (subset_univ _) (fun a _ ha => by simp [Arena.cost,ho x a ha])

theorem cross_survivors (h : Fits F G.graph.Adj z L) (hr : Patched L N z)
    (he : ∀ x, (∑ a, energy (N x a-answers L x a)) ≤ 8*(G.allowed x).card*z^2*d)
    (ho : ∀ x a, a ∉ G.allowed x → N x a = 0)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ c, G.cost N x y a c) ≤
      51*(G.allowed x).card*(G.allowed y).card*z^2*d := by
  rw [cost_restricted G ho]
  have h₀ := sum_le_sum (s := G.allowed x) fun a _ =>
    sum_le_sum (s := G.allowed y) fun c _ => cross_entry h hr hxy ht a c
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h₀
  have hb (i) : (∑ a ∈ G.allowed i, energy (N i a-answers L i a)) ≤
      8*(G.allowed i).card*z^2*d :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => energy_nonneg _)).trans (he i)
  refine h₀.trans ?_
  have hx := mul_le_mul_of_nonneg_left (hb x) (Nat.cast_nonneg (α := ℝ) (G.allowed y).card)
  have hy := mul_le_mul_of_nonneg_left (hb y) (Nat.cast_nonneg (α := ℝ) (G.allowed x).card)
  linarith only [hx,hy]

theorem surviving_total (h : Fits F G.graph.Adj z L) (hr : Patched L N z)
    (he : ∀ x, (∑ a, energy (N x a-answers L x a)) ≤ 8*(G.allowed x).card*z^2*d)
    (ho : ∀ x a, a ∉ G.allowed x → N x a = 0)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) :
    (∑ a, ∑ c, G.cost N x y a c) ≤ 16*((G.vertices.card:ℝ)*z)^2*d := by
  have hx : ((G.allowed x).card:ℝ) + (G.allowed y).card ≤ G.vertices.card :=
    by exact_mod_cast G.two_sizes hxy
  have hc : 51*((G.allowed x).card:ℝ)*(G.allowed y).card ≤ 16*(G.vertices.card:ℝ)^2 := by
    have hh := pow_le_pow_left₀ (by positivity) hx 2
    have hp : 0 ≤ ((G.allowed x).card:ℝ) * (G.allowed y).card := by positivity
    nlinarith [sq_nonneg (((G.allowed x).card:ℝ)-(G.allowed y).card)]
  rw [mul_pow,← mul_assoc (16:ℝ)]
  exact (cross_survivors h hr he ho hxy ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (Nat.cast_nonneg d))

end BoundaryDomains.Saturation
