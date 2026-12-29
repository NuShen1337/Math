import Theoretical.Bounds.SharpCharge.EdgeRange

/-! # The Frobenius inner product of adjoint-paired edge blocks is real -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

open scoped InnerProductSpace
variable [Fintype V]

theorem paired_inner (hS : ∀ i j, E i j → E j i)
    {A B : Square d} (ha : Aᴴ = A) (hb : Bᴴ = B) (W : Frames ℂ d r) :
    ⟪test E W A,test E W B⟫_ℂ = (⟪test E W A,test E W B⟫_ℝ:ℂ) := by
  let X := test E W A
  let Y := test E W B
  have h : star ⟪X,Y⟫_ℂ = ⟪X,Y⟫_ℂ := by
    let τ : (Σ i j : V, Fin (r i) × Fin (r j)) ≃ (Σ i j : V, Fin (r i) × Fin (r j)) :=
      ⟨fun ⟨i,j,a,b⟩ => ⟨j,i,b,a⟩,fun ⟨i,j,a,b⟩ => ⟨j,i,b,a⟩,fun _ => rfl,fun _ => rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_sum]
    apply Fintype.sum_equiv τ
    rintro ⟨i,j,a,b⟩
    change star (Y ⟨i,j,a,b⟩ * star (X ⟨i,j,a,b⟩)) =
      Y ⟨j,i,b,a⟩ * star (X ⟨j,i,b,a⟩)
    unfold X Y
    rw [star_mul,pair_entry hS ha i j a b,pair_entry hS hb i j a b,mul_comm]
  apply Complex.ext
  · change (⟪X,Y⟫_ℂ).re = (Complex.ofReal (⟪X,Y⟫_ℝ)).re
    have h₁ := norm_add_sq (𝕜:=ℂ) X Y
    change ‖X+Y‖^2 = ‖X‖^2 + 2*(⟪X,Y⟫_ℂ).re + ‖Y‖^2 at h₁
    rw [Complex.ofReal_re]
    linarith [norm_add_sq_real X Y]
  have hi := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at hi
  rw [Complex.ofReal_im]
  change (⟪X,Y⟫_ℂ).im = 0
  linarith

end BoundaryDomains.Bounds.Budget
