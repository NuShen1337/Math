import Statement.Bounds.Budget.HermitianCode

/-! # The real coordinate map is a bijection on Hermitian matrices -/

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

theorem code_unpack (v : Herm d) : code d (unpack d v) = v := by
  ext ⟨i,j⟩
  simp [code,unpack]
  ring

theorem unpack_hermitian (v : Herm d) : (unpack d v)ᴴ = unpack d v := by
  ext i j
  apply Complex.ext <;> simp [unpack] <;> ring

theorem unpack_code (h : Xᴴ = X) : unpack d (code d X) = X := by
  ext i j
  have he : X j i = star (X i j) := (congrArg (fun A : Square d => A j i) h).symm
  apply Complex.ext <;> simp [code,unpack,he]; ring

theorem sandwich_hermitian (U : Block ℂ d n) {A : Square n} (ha : Aᴴ = A) :
    (sandwich U A)ᴴ = sandwich U A := by
  change (U*A*Uᴴ)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha,
    ← Matrix.mul_assoc]
  rfl

theorem compress_hermitian (U : Block ℂ d n) (h : Xᴴ = X) :
    (compress U X)ᴴ = compress U X := by
  change (Uᴴ*X*U)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h,
    ← Matrix.mul_assoc]
  rfl

theorem herm_dim (d : ℕ) : finrank ℝ (Herm d) = d^2 := by
  rw [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,pow_two]

end BoundaryDomains.Bounds.Budget
