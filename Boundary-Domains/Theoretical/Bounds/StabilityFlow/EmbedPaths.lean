import Theoretical.Bounds.StabilityFlow.AmbientLift
import Theoretical.Bounds.Volume.GramDerivative

/-! # Extending a trajectory by zero in every added coordinate -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem extend_velocity (n : ℕ) (P : Table V d) (i : V) :
    velocity (fun j => extend n (P j)) i = extend n (velocity P i) := by
  simp only [velocity,extend_mass,extend_mul]
  simp only [extend,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.add_mul,Matrix.mul_add]

theorem extend_path (n : ℕ) (h : IsPath P Q) :
    IsPath (fun i => extend n (P i)) (fun s i => extend n (Q s i)) := by
  refine ⟨by simp only [h.1],fun t ht => hasDerivAt_pi.mpr fun i => ?_⟩
  rw [extend_velocity]
  have hd := compress_deriv (g := fun s => Q s i) (hasDerivAt_pi.mp (h.2 t ht) i)
    (inc d n)ᴴ
  rw [conjTranspose_conjTranspose] at hd
  exact hd

end BoundaryDomains.Bounds.Flow
