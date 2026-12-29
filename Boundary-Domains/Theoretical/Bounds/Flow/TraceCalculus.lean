import Theoretical.Bounds.Flow.Spinning
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Differentiating the real trace and finite mass sums -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable {t : ℝ}

theorem real_trace_deriv {g : ℝ → Square d} {A : Square d} (h : HasDerivAt g A t) :
    HasDerivAt (fun s => (g s).trace.re) A.trace.re t := by
  let L : Square d →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem trace_square_deriv {g : ℝ → Square d} {A : Square d} (h : HasDerivAt g A t)
    (he : (g t)ᴴ = g t) :
    HasDerivAt (fun s => (g s*g s).trace.re) (2*pair (g t) A) t := by
  have hd := real_trace_deriv (h.mul h)
  rw [trace_add,trace_mul_comm A,Complex.add_re,← two_mul] at hd
  rw [pair,he]
  exact hd

variable [Fintype V] {Q : ℝ → Table V d} {M : Table V d}

theorem mass_deriv (h : HasDerivAt Q M t) :
    HasDerivAt (fun s => mass (Q s)) (mass M) t := by
  exact HasDerivAt.fun_sum (A := fun i s => Q s i) (A' := M) fun i _ => hasDerivAt_pi.mp h i

theorem value_deriv (h : HasDerivAt Q M t) (hp : ∀ i, IsProjection (Q t i))
    (P : Table V d) :
    HasDerivAt (fun s => value P (Q s))
      (2*(∑ i, pair (mass (Q t)) (M i)) / totalRank P) t := by
  have hd := trace_square_deriv (mass_deriv h) (mass_star fun i => (hp i).hermitian)
  rw [show mass M = ∑ i, M i by rfl,pair_sum] at hd
  exact hd.div_const _

end BoundaryDomains.Bounds.Flow
