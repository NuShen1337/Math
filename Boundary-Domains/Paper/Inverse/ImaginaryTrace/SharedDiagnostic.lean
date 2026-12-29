import Statement.Inverse.ImaginaryTrace.ComponentWeight
import Paper.Inverse.ImaginaryTrace.FiniteComponents
import Paper.Inverse.ImaginaryTrace.ImperfectCenter

/-! # The same sign corner controls every component and every additional relation -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program Tracial RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ} {ε t : ℚ}

theorem joint_diagnostic {N : κ → Bool → ℕ} (hN : ∀ k b, 0 < N k b)
    (hε : 0 < ε) (h : κ → Expr ι) (t : κ → Bool → ℚ) (hd : 0 < d)
    {X : Table (JointVars ι κ) d} (hx : Feasible .complex X) {δ : ℝ}
    (hδ : ∀ i, ((eval X (jointTests N t ε h i)).rank:ℝ) / d ≤ δ) :
    ∃ (r : ℕ) (Y : Table (JointVars ι κ) r),
      0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧ Feasible .complex Y ∧
      Y imaginaryUnit = Complex.I • (1 : Square r) ∧
      (∀ f : Expr (JointVars ι κ), ((eval Y f).rank:ℝ) / r ≤
        2 * (((eval X f).rank:ℝ) / d + 6 * (occurrences (fun _ => 1) f:ℝ) * δ)) ∧
      ∀ k b, ‖(part (mean (eval (Y ∘ original) (h k))) b:ℂ) - (t k b:ℂ)‖ ≤
        (ε:ℝ) + componentWeight N t ε h k b * δ := by
  obtain ⟨hs,hc⟩ := joint_defects N t ε h X hδ
  obtain ⟨r,Y,hr,hu,hb,hy,hj,hf⟩ := approximate_center imaginaryUnit hd hx hs hc
  refine ⟨r,Y,hr,hu,hb,hy,hj,hf,fun k b => ?_⟩
  let inst : NeZero r := ⟨hr.ne'⟩
  apply (joint_finite hN hε h t hy hj k b).trans
  have hn : 0 ≤ weight (component (h k) b) + ‖(t k b:ℂ)‖ + (ε:ℝ) :=
    add_nonneg (add_nonneg (weight_nonneg _) (norm_nonneg _)) (by positivity)
  rw [componentWeight,mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hf _).trans ?_) hn)
  rw [mul_assoc 2,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hδ _) le_rfl) (by norm_num)

end BoundaryDomains.Moment
