import Statement.Bounds.EdgeValue.TailData

/-! # Supporting lines for the infimum over exponential weights -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem quote_nonempty (c h : ℝ) : c+h ∈ quotes c h := by
  exact ⟨0,le_rfl,by simp [add_comm]⟩

theorem dual_le (hx : ∀ u : ℝ, 0 ≤ u → (1+u)*x ≤ h + Real.exp u*c) :
    x ≤ adjusted c h ∧ adjusted c h ≤ c+h := by
  have hl : x ∈ lowerBounds (quotes c h) := by
    rintro _ ⟨u,hu,rfl⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hx u hu
  exact ⟨le_csInf ⟨_,quote_nonempty c h⟩ (fun _ hy => hl hy),
    csInf_le ⟨x,hl⟩ (quote_nonempty c h)⟩

theorem invoice_log (hc : 0 < c) (hx : 0 < x)
    (hu : (1+Real.log (x/c))*x ≤ h + Real.exp (Real.log (x/c))*c) :
    x*Real.log (x/c) ≤ h := by
  rw [Real.exp_log (by positivity),div_mul_cancel₀ _ hc.ne'] at hu
  linarith

end BoundaryDomains.Bounds.Capacity
