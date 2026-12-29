import Theoretical.Inverse.TracePadding.SmallRemainder
import Theoretical.Inverse.Orders.EveryOrder

/-! # One placement preserves every bounded test of every polynomial spectrum -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

theorem slow_spectra {a : ℕ → ℕ} (ha : ∀ j, 0 < a j)
    (X : ∀ j, Table V (a j)) (hx : ∀ j, Feasible F (X j)) :
    ∃ (j b r : ℕ → ℕ) (Y : ∀ n, Table V n), Tendsto j atTop atTop ∧
      Tendsto b atTop atTop ∧ Tendsto (fun n => (a (j n):ℝ)/n) atTop (𝓝 0) ∧
      Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 0) ∧
      (∀ n, ∃ e : a (j n)*b n + r n = n, r n < a (j n) ∧ Feasible F (Y n) ∧
        ∀ v, Y n v = e ▸ diagonalPair (amplify (b n) (X (j n) v),(1 : Square (r n)))) ∧
      ∀ (p : Expr V) (f : ℝ → ℝ) (M : ℝ), (∀ t, 0 ≤ t → |f t| ≤ M) →
        Tendsto (fun n => singularTotal (eval (Y n) p) f/n -
          singularTotal (eval (X (j n)) p) f / a (j n)) atTop (𝓝 0) := by
  obtain ⟨j,b,r,Y,hj,hb,he,hr,hY⟩ := slow_copy ha X hx
  refine ⟨j,b,r,Y,hj,hb,he,hr,?_,?_⟩
  · intro n
    obtain ⟨e,hl,hu,hv,_⟩ := hY n
    exact ⟨e,hl,hu,hv⟩
  intro p f M hf
  have hu := hr.const_mul (2*M)
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨e,_,_,_,hc⟩ := hY n
  rw [Real.norm_eq_abs]
  exact padded_difference (ha _) hn e (hc p) hf

end BoundaryDomains.Program
