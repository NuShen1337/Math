import Theoretical.Bounds.Flow.Spinning
import Theoretical.Bounds.Flow.UnitarySet
import Theoretical.Bounds.Flow.SmoothField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Preservation of the identity Gram matrix along the rotating frames -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {U : ℝ → Table V d} {t a : ℝ}

theorem gram_stationary (hp : ∀ i, IsProjection (P i))
    (hd : HasDerivAt U (turn P (U t)) t) (i : V) :
    HasDerivAt (fun s => (U s i)ᴴ * U s i) 0 t := by
  let K := spin (orbit P (U t)) i
  have hk : Kᴴ = -K := spin_skew (orbit_hermitian hp (U t)) i
  have hi : HasDerivAt (fun s => U s i) (K * U t i) t := hasDerivAt_pi.mp hd i
  have hh : HasDerivAt (fun s => (U s i)ᴴ) ((K * U t i)ᴴ) t := hi.star
  have he := hh.mul hi
  rw [conjTranspose_mul,hk,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,neg_add_cancel] at he
  exact he

theorem stays_unitary (hp : ∀ i, IsProjection (P i)) (ha : 0 ≤ a) (hu : U 0 ∈ frames V d)
    (hd : ∀ s ∈ Set.Icc 0 a, HasDerivAt U (turn P (U s)) s) : U a ∈ frames V d := by
  intro i
  exact (initially_constant (g := fun s => (U s i)ᴴ * U s i) ha
    (fun s hs => gram_stationary hp (hd s hs) i)).trans (hu i)

theorem global_turn (hp : ∀ i, IsProjection (P i)) :
    ∃ U : ℝ → Table V d, U 0 = (fun _ => 1) ∧
      (∀ t ≥ 0, HasDerivAt U (turn P (U t)) t) ∧ ∀ t ≥ 0, U t ∈ frames V d := by
  have hi : (fun _ => 1) ∈ frames V d := fun i => by simp
  exact Continuation.compact_solution (smooth_turn P) (compact_frames V d)
    (fun _ _ ha hu hd => stays_unitary hp ha hu hd) hi

end BoundaryDomains.Bounds.Flow
