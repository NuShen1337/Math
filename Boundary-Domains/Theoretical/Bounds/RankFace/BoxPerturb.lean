import Theoretical.Bounds.Compression.Energy
import Statement.Bounds.Budget.HermitianCode

/-! # No feasible line through a maximizer of the energy on the minimum face -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

variable {Z : Type} [AddCommGroup Z] [Module ℝ Z]

theorem extreme_line (f : Square d →ₗ[ℝ] Z)
    (ht : ∀ A : Square d, 0 ≤ A → A ≤ L • (1 : Square d) → f A = f 1 →
      X.trace.re ≤ A.trace.re ∧ (A.trace.re = X.trace.re → energy A ≤ energy X))
    (hX : f X = f 1) (hf : f Y = 0) (hl : -X ≤ Y) (hr : Y ≤ X)
    (hu : Y ≤ L • (1 : Square d) - X) (hd : -Y ≤ L • (1 : Square d) - X) :
    Y = 0 := by
  have hp := ht (X+Y) (neg_le_iff_add_nonneg'.mp hl)
    (by rw [add_comm]; exact le_sub_iff_add_le.mp hu) (by rw [map_add,hX,hf,add_zero])
  have hn := ht (X+ -Y) (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr hr)
    (by rw [add_comm]; exact le_sub_iff_add_le.mp hd) (by rw [map_add,map_neg,hX,hf,neg_zero,add_zero])
  have ha := hp.1
  have hb := hn.1
  simp only [trace_add,trace_neg,Complex.add_re,Complex.neg_re] at ha hb
  have ep := hp.2 (by simp only [trace_add,Complex.add_re]; linarith)
  have en := hn.2 (by simp only [trace_add,trace_neg,Complex.add_re,Complex.neg_re]; linarith)
  rw [← one_smul ℝ Y,energy_expand] at ep
  rw [← neg_one_smul ℝ Y,energy_expand] at en
  apply (energy_zero Y).mp
  linarith [energy_nonneg Y]

end BoundaryDomains.Bounds.Budget
