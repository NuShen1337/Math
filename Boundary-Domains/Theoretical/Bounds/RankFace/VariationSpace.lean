import Theoretical.Bounds.Budget.CodeInverse
import Theoretical.Foundations.Coefficients.ColumnSupport
import Theoretical.Foundations.Costs.SupportBasis

/-! # An isometry onto the common interior range -/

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

theorem image_basis (A : Block ℂ d n) :
    ∃ (B : Block ℂ d A.rank) (C : Block ℂ n A.rank), Bᴴ*B = 1 ∧ A*C = B ∧ B*Bᴴ*A = A := by
  obtain ⟨P,D,hp,_,_,h1,h2,h3⟩ := range_matrix (F:=.complex) (A:=A)
    (by intro i j; simp [Coeff.admits])
  rw [← h3]
  obtain ⟨B,hb,he⟩ := hp.basis
  exact ⟨B,D*B,hb,by rw [← Matrix.mul_assoc,h2]; exact
      (congrArg (fun Z => Z*B) he.symm).trans (by rw [Matrix.mul_assoc,hb,Matrix.mul_one]),
    by rw [he,h1]⟩

theorem interior_variation {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    [FiniteDimensional ℝ Z] (f : Square d →ₗ[ℝ] Z)
    (h : finrank ℝ Z < (X*Y).rank^2) :
    ∃ A : Square d, Aᴴ = A ∧ f A = 0 ∧ A ≠ 0 ∧
      ∃ B : Square d, Bᴴ = B ∧ A = (X*Y)*B*(X*Y)ᴴ := by
  obtain ⟨U,C,hu,hc,_⟩ := image_basis (X*Y)
  let g := f ∘ₗ sandwich U ∘ₗ unpack (X*Y).rank
  have hn := LinearMap.ker_ne_bot_of_finrank_lt (f:=g) (by rw [herm_dim]; exact h)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨sandwich U (unpack _ v),sandwich_hermitian _ (unpack_hermitian _),
    LinearMap.mem_ker.mp hv,?_,sandwich C (unpack _ v),sandwich_hermitian _ (unpack_hermitian _),?_⟩
  · intro he
    change U * unpack _ v * Uᴴ = 0 at he
    have hm := congrArg (fun A => Uᴴ*A*U) he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
      Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at hm
    apply hne
    rw [← code_unpack v,hm,map_zero]
  change U * unpack _ v * Uᴴ = (X*Y) * (C * unpack _ v * Cᴴ) * (X*Y)ᴴ
  rw [← Matrix.mul_assoc (X*Y) _ Cᴴ,← Matrix.mul_assoc (X*Y) C _,hc,
    Matrix.mul_assoc _ Cᴴ,← conjTranspose_mul,hc]

end BoundaryDomains.Bounds.Budget
