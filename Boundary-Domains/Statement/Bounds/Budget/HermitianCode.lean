import Statement.Bounds.Inertia.InertiaData
import Statement.Bounds.Flow.FlowData

/-! # Real Euclidean coordinates for Hermitian matrices -/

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

abbrev Herm (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

def code (d : ℕ) : Square d →ₗ[ℝ] Herm d where
  toFun A := WithLp.toLp 2 fun i => (A i.1 i.2).re + (A i.1 i.2).im
  map_add' A B := by
    ext i
    simp
    ring
  map_smul' c A := by
    ext i
    simp
    ring

def unpack (d : ℕ) : Herm d →ₗ[ℝ] Square d where
  toFun v := of fun i j =>
    ⟨(v (i,j)+v (j,i))/2,(v (i,j)-v (j,i))/2⟩
  map_add' A B := by
    ext i j; apply Complex.ext <;> simp <;> ring
  map_smul' c A := by
    ext i j; apply Complex.ext <;> simp <;> ring

def sandwich (U : Block ℂ d k) : Square k →ₗ[ℝ] Square d where
  toFun X := U*X*Uᴴ
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def compress (U : Block ℂ d k) : Square d →ₗ[ℝ] Square k where
  toFun X := Uᴴ*X*U
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

end BoundaryDomains.Bounds.Budget
