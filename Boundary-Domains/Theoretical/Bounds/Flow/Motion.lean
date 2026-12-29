import Theoretical.Bounds.Flow.Spinning
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Differentiating the conjugated projections -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {U : ℝ → Table V d} {t : ℝ}

theorem orbit_derivative (hp : ∀ i, IsProjection (P i))
    (hu : U t ∈ frames V d) (hd : HasDerivAt U (turn P (U t)) t) :
    HasDerivAt (fun s => orbit P (U s)) (velocity (orbit P (U t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  let K := spin (orbit P (U t)) i
  have hk : Kᴴ = -K := spin_skew (orbit_hermitian hp (U t)) i
  have hi : HasDerivAt (fun s => U s i) (K * U t i) t := hasDerivAt_pi.mp hd i
  have hh : HasDerivAt (fun s => (U s i)ᴴ) ((K * U t i)ᴴ) t := hi.star
  rw [conjTranspose_mul,hk,Matrix.mul_neg] at hh
  have he := (hi.mul_const (P i)).mul hh
  rw [← commutator (orbit_proj hp hu) i]
  change HasDerivAt _ (K * orbit P (U t) i - orbit P (U t) i * K) t
  unfold orbit
  change HasDerivAt (fun s => U s i * P i * (U s i)ᴴ) _ t at he
  simp only [Matrix.mul_neg,← sub_eq_add_neg,Matrix.mul_assoc] at he ⊢
  exact he

end BoundaryDomains.Bounds.Flow
