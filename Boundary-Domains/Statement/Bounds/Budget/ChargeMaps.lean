import Statement.Bounds.Budget.HermitianCode

/-! # Edge maps and positive inertia at a fixed spectral cut -/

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

variable [Fintype V]

abbrev EdgeSpace (r : V → ℕ) :=
  EuclideanSpace ℂ (Σ i j : V, Fin (r i) × Fin (r j))

def test (E : V → V → Prop) (W : Frames ℂ d r) : Square d →ₗ[ℝ] EdgeSpace r where
  toFun X := WithLp.toLp 2 fun ⟨i,j,a,b⟩ =>
    if E i j then ((W i)ᴴ*X*W j) a b else 0
  map_add' X Y := by
    ext ⟨i,j,a,b⟩
    simp [Matrix.mul_add,Matrix.add_mul]
    split <;> simp
  map_smul' c X := by
    ext ⟨i,j,a,b⟩
    simp [Matrix.mul_smul,Matrix.smul_mul]

def firstMap (E : V → V → Prop) (U : Block ℂ d n) (W : Frames ℂ d r) :
    Herm n →ₗ[ℝ] EdgeSpace r := (test E W) ∘ₗ sandwich U ∘ₗ unpack n

/-- On the first summand the map is zero. Extending it by zero keeps its
product with its adjoint unchanged. -/
def secondMap (E : V → V → Prop) (U : Block ℂ d n) (W : Frames ℂ d r) :
    Herm d →ₗ[ℝ] EdgeSpace r :=
  (test E W) ∘ₗ (LinearMap.id - sandwich U ∘ₗ compress U) ∘ₗ unpack d

def inertia (E : V → V → Prop) (U : Block ℂ d n) (W : Frames ℂ d r) (p : ℝ) : ℕ :=
  positiveIndex (difference (firstMap E U W) (secondMap E U W) p)

end BoundaryDomains.Bounds.Budget
