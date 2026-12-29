import Theoretical.Inverse.Counter.ZeroSelect
import Theoretical.Inverse.Counter.PickValues

/-! # The other zero test costs the same on a counter equal to one -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

theorem zero_bit (h : D.Close x A (scalar (dyad 0)))
    (g : D.rk ((1-X)*((1-A)*Y-scalar (1/2))) ≤ x) :
    D.rk (1-X) ≤ 2*x := by
  rw [dyad_zero,scalar_one] at h
  have he := (h.symm.right Y).left (1-X)
  have hv : D.rk ((1-X)*((1-A)*Y)) ≤ x := by
    simpa only [Scale.Close,← mul_sub,← sub_mul] using he
  have hx := D.rank_diff ((1-X)*(scalar (1/2))) ((1-X)*((1-A)*Y))
  rw [D.rank_symm,← mul_sub] at hx
  exact drop_scalar (by norm_num : (1/2:ℚ) ≠ 0) (hx.trans (by linarith))

theorem read_bit (h : D.Close x A (scalar (dyad n)))
    (g : D.rk (X*(1-A)) ≤ x) (f : D.rk ((1-X)*((1-A)*Y-scalar (1/2))) ≤ x) :
    D.Close (2*x) (if bit n then X else 1-X) 1 := by
  by_cases hn : n=0
  · subst n
    have he : D.Close (2*x) 1 X := zero_bit h f
    exact he.symm
  · simp only [bit,hn,decide_false,Bool.false_eq_true,↓reduceIte,Scale.Close]
    rw [D.rank_symm,sub_sub_cancel]
    exact nonzero_bit hn h g

end BoundaryDomains.Controller
