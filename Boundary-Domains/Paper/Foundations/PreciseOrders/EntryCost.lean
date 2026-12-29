import Theoretical.Foundations.PreciseOrders.LeastDenominators
import Paper.Foundations.Resources.DenominatorCost
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # The integral inequalities at the least positive vertex denominators -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {E : V → V → Prop} {d b c : ℕ}
variable {z ε t : ℝ} {P Q : Square d} {F : Coeff}

theorem exact_denominator (hf : F = .rational ∨ F = .gaussian)
    (hc : ∀ i j, F.admits (P i j)) :
    ∃ b : ℕ, IsLeast {n : ℕ | 0 < n ∧ ∃ A : Block GaussianInt d d,
      A.map GaussianInt.toComplex = (n:ℂ) • P} b := by
  apply least_denominator
  rcases hf with rfl|rfl
  · intro i j
    obtain ⟨q,hq⟩ := hc i j
    rw [hq]
    exact Coeff.rational_scalar _ _
  · exact hc

theorem least_integral_product (hp : IsProjection P) (hq : IsProjection Q)
    (hP : ∀ i j, Coeff.gaussian.admits (P i j))
    (hQ : ∀ i j, Coeff.gaussian.admits (Q i j)) :
    ∃ b c : ℕ,
      IsLeast {n : ℕ | 0 < n ∧ ∃ A : Block GaussianInt d d,
        A.map GaussianInt.toComplex = (n:ℂ) • P} b ∧
      IsLeast {n : ℕ | 0 < n ∧ ∃ A : Block GaussianInt d d,
        A.map GaussianInt.toComplex = (n:ℂ) • Q} c ∧
      ((P*Q).rank:ℝ) ≤ (b:ℝ)*c*(P*Q).trace.re ∧
      (0 < (P*Q).rank → 1 ≤ (b:ℝ)*c*‖P*Q‖^2) := by
  obtain ⟨b,hb⟩ := least_denominator hP
  obtain ⟨c,hc⟩ := least_denominator hQ
  obtain ⟨U,hu⟩ := hb.1.2
  obtain ⟨W,hw⟩ := hc.1.2
  obtain ⟨hl,hn⟩ := cleared_edge hp hq hb.1.1 hc.1.1 U W hu hw
  refine ⟨b,c,hb,hc,hl,fun hr => hn (fun h => ?_)⟩
  simp [h] at hr

theorem least_vertex_cost [Fintype V] (E : V → V → Prop) (T : Table V d)
    (hf : F = .rational ∨ F = .gaussian) (hp : ∀ v, IsProjection (T v))
    (hc : ∀ v i j, F.admits (T v i j)) :
    ∃ b : V → ℕ, (∀ v, IsLeast {n : ℕ | 0 < n ∧ ∃ A : Block GaussianInt d d,
      A.map GaussianInt.toComplex = (n:ℂ) • T v} (b v)) ∧
      score T - optimum F E d 0 ≤ (violations E T 0:ℝ)/d ∧
      (violations E T 0:ℝ)/d ≤
        (∑ v, ∑ u, if E u v then (b u:ℝ)*b v*(T u * T v).trace.re else 0)/d := by
  choose b hb using fun v => exact_denominator hf (hc v)
  exact ⟨b,hb,denominator_cost E T hp hc b (fun v => (hb v).1.1)
    (fun v => (hb v).1.2)⟩

end BoundaryDomains.OrderAudit
