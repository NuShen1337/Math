import Theoretical.Bounds.StabilityFlow.VelocityLip
import Mathlib.Analysis.ODE.Gronwall

/-! # Stability and uniqueness of the projection dynamics -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

variable {S : Table V d} {U : ℝ → Table V d}

theorem trajectory_distance (hq : IsPath P Q) (hu : IsPath S U)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hs : ∀ t ≥ 0, ∀ i, IsProjection (U t i))
    (ht : 0 ≤ T) :
    ‖Q T-U T‖ ≤ ‖P-S‖ * Real.exp (5 * Fintype.card V * T) := by
  have he := dist_le_of_trajectories_ODE_of_mem (a := (0:ℝ)) (b := T)
    (v := fun _ => velocity (V := V) (d := d))
    (s := fun _ => {P : Table V d | ∀ i, IsProjection (P i)})
    (f := Q) (g := U) (δ := dist P S) (fun _ _ => velocity_lipschitz V d)
    (fun s h => (hq.2 s h.1).continuousAt.continuousWithinAt)
    (fun s h => (hq.2 s h.1).hasDerivWithinAt) (fun s h => hp s h.1)
    (fun s h => (hu.2 s h.1).continuousAt.continuousWithinAt)
    (fun s h => (hu.2 s h.1).hasDerivWithinAt) (fun s h => hs s h.1)
    (by rw [hq.1,hu.1]) T ⟨ht,le_rfl⟩
  simpa [dist_eq_norm] using he

theorem projection_uniqueness (hq : IsPath P Q) (hu : IsPath P U)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hs : ∀ t ≥ 0, ∀ i, IsProjection (U t i))
    (ht : 0 ≤ T) : Q T = U T := by
  have h := trajectory_distance hq hu hp hs ht
  simpa [sub_eq_zero] using h

end BoundaryDomains.Bounds.Flow
