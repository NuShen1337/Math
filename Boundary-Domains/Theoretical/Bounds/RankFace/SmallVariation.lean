import Theoretical.Bounds.RankFace.RelativeBound
import Theoretical.Bounds.Budget.CodeInverse

/-! # Two-sided feasibility on the interior spectral subspace -/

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

theorem simultaneous_scale (a b : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t*a ≤ 1 ∧ t*b ≤ 1 := by
  let u := max 1 (max a b)
  have h : 0 < u := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨u⁻¹,inv_pos.mpr h,?_,?_⟩ <;> rw [inv_mul_le_iff₀ h, mul_one]
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

theorem small_variation (hx : 0 ≤ X) (hu : X ≤ L • (1 : Square d))
    (hb : Hᴴ = H) (ha : Y = (X*(L • (1 : Square d)-X))*H*(X*(L • (1 : Square d)-X))ᴴ) :
    ∃ t : ℝ, 0 < t ∧ -X ≤ t • Y ∧ t • Y ≤ X ∧
      t • Y ≤ L • (1 : Square d)-X ∧ -(t • Y) ≤ L • (1 : Square d)-X := by
  let R := L • (1 : Square d)-X
  have hr : 0 ≤ R := sub_nonneg.mpr hu
  have hr' : R ≤ L • (1 : Square d) := sub_le_self _ hx
  have hh (A B : Square d) (he : Aᴴ = A) (ht : Y = A*B*H*(A*B)ᴴ) :
      Y = A*sandwich B H*A := by
    rw [ht,conjTranspose_mul,he]
    change A*B*H*(Bᴴ*A) = A*(B*H*Bᴴ)*A
    simp only [Matrix.mul_assoc]
  have hl := hh X R hx.posSemidef.isHermitian.eq ha
  have hv := hh R X hr.posSemidef.isHermitian.eq
    (by rw [← show X*R = R*X from commute_diff X L]; exact ha)
  obtain ⟨t,ht,h₁,h₂⟩ := simultaneous_scale (‖sandwich R H‖*L) (‖sandwich X H‖*L)
  obtain ⟨h1,h2⟩ := bound_perturb hx hu (sandwich_hermitian _ hb) ht.le h₁
  obtain ⟨h3,h4⟩ := bound_perturb hr hr' (sandwich_hermitian _ hb) ht.le h₂
  rw [← hl] at h1 h2
  rw [← hv] at h3 h4
  exact ⟨t,ht,by simpa using neg_le_neg h2,h1,h3,h4⟩

end BoundaryDomains.Bounds.Budget
