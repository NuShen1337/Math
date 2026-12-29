import Theoretical.Bounds.Observation.CompressionMass
import Theoretical.Bounds.Volume.GramDerivative
import Theoretical.Bounds.StabilityFlow.TrajectoryDistance

/-! # Removing unused coordinates leaves the complete trace trajectory unchanged -/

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
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

variable {S : Table V n} {Q : ℝ → Table V n}

theorem lift_projection (hi : Uᴴ*U=1) {A : Square n} (ha : IsProjection A) :
    IsProjection (sandwich U A) := by
  exact ⟨sandwich_hermitian U ha.hermitian,by rw [lift_multiply hi,ha.idem]⟩

theorem lift_velocity (hi : Uᴴ*U=1) (S : Table V n) (i : V) :
    velocity (fun j => sandwich U (S j)) i = sandwich U (velocity S i) := by
  simp only [velocity,lift_mass,lift_multiply hi,map_smul,map_add,map_sub]

theorem lift_path (hi : Uᴴ*U=1) (hq : IsPath S Q) :
    IsPath (fun j => sandwich U (S j)) (fun t j => sandwich U (Q t j)) := by
  refine ⟨by simp only [hq.1],fun t ht => hasDerivAt_pi.mpr fun i => ?_⟩
  rw [lift_velocity hi]
  have h := compress_deriv (g:=fun s => Q s i) (hasDerivAt_pi.mp (hq.2 t ht) i) Uᴴ
  rw [conjTranspose_conjTranspose] at h
  exact h

theorem lift_value (hi : Uᴴ*U=1)
    (hr : totalRank S = totalRank P) (B : Table V n) :
    value P (fun j => sandwich U (B j)) = value S B := by
  rw [value,value,lift_mass,lift_multiply hi,hr]
  have ht (A : Square n) : (sandwich U A).trace = A.trace := by
    change (U*A*Uᴴ).trace = _
    rw [trace_mul_comm,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [ht]

end BoundaryDomains.Bounds.Budget
