import Theoretical.Bounds.Placement.SevenAxes
import Theoretical.Inverse.Orders.Scalar
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Rational coefficients giving both possible column lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem rational_length (hr : 16*k+5 < r) :
    ∃ x a b c y : ℚ, r*x = 16*k ∧ x^2+a^2+b^2+c^2+y^2 = (r:ℚ)^2+1 := by
  let x : ℚ := 16*k/(r:ℚ)
  have hr' : (16 : ℚ)*k + 5 < r := by exact_mod_cast hr
  have hp : 0 < (r:ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) k]
  have hx : x < 1 := (div_lt_one hp).mpr (by linarith)
  have hx' : 0 ≤ x := by unfold x;positivity
  obtain ⟨a,b,c,y,h⟩ := rational_four_squares
    (q := (r:ℚ)^2 + 1 - x^2) (by nlinarith [sq_nonneg (r:ℚ)])
  exact ⟨x,a,b,c,y,by unfold x;field_simp,by linarith⟩

theorem seven_coefficients (T : Finset (Fin s)) (hr : 16*k+5 < r) :
    ∃ f : Fin 7 → Square s, (∀ i, Entries .rational (f i)) ∧
      (r : ℂ) • f 0 = (16 : ℂ) • gapBlock k T ∧
      (∑ i, (f i)ᴴ * f i) = ((r^2+1 : ℕ) : ℂ) • (1 : Square s) := by
  obtain ⟨x,a,b,c,y,hx,he⟩ := rational_length hr
  let D := 1-mask T
  let H := mask T
  have hd : IsProjection D := Residual.complement (mask_proj T)
  have hh : IsProjection H := mask_proj T
  have fh : Entries .rational H := mask_entries _ T
  have fd : Entries .rational D := (Entries.one _).sub fh
  let f : Fin 7 → Square s := ![(x:ℂ) • D,(a:ℂ) • D,(b:ℂ) • D,(c:ℂ) • D,
    (y:ℂ) • D,((r:ℚ):ℂ) • H,((1:ℚ):ℂ) • H]
  refine ⟨f,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp only [f] <;>
      first | exact fd.smul (Coeff.rational_scalar _ _) | exact fh.smul (Coeff.rational_scalar _ _)
  · change (r:ℂ) • ((x:ℂ) • D) = (16:ℂ) • (k • D)
    have hh' : (r:ℂ) * x = 16*k := by exact_mod_cast hx
    rw [smul_smul,hh',mul_smul,Nat.cast_smul_eq_nsmul]
  · simp only [Fin.sum_univ_succ,f,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,self_factor hd,self_factor hh]
    have hh' : (x:ℂ)^2+(a:ℂ)^2+(b:ℂ)^2+(c:ℂ)^2+(y:ℂ)^2 = (r:ℂ)^2+1 := by
      exact_mod_cast he
    push_cast
    rw [← add_assoc,← add_assoc,← add_assoc,← add_assoc,← add_smul,← add_smul,← add_smul,
      ← add_smul,hh']
    unfold D H
    module

end BoundaryDomains.Bounds.Capacity
