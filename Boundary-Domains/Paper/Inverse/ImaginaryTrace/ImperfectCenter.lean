import Theoretical.Inverse.ImaginaryTrace.RelativeCost
import Paper.Inverse.ImaginaryTrace.MeanParts

/-! # An explicit error bound for approximately central imaginary units -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program Tracial RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ} {ε t : ℚ}

theorem approximate_center (j : ι) {X : Table ι d} (hd : 0 < d)
    (hx : Feasible .complex X) {δ : ℝ}
    (hs : (signDefect j X:ℝ) / d ≤ δ)
    (hc : ∀ i, (crossingDefect j X i:ℝ) / d ≤ δ) :
    ∃ (r : ℕ) (Y : Table ι r), 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧ Feasible .complex Y ∧
      Y j = Complex.I • (1 : Square r) ∧ ∀ f : Expr ι,
        ((eval Y f).rank:ℝ) / r ≤ 2 * (((eval X f).rank:ℝ) / d +
          6 * (occurrences (fun _ => 1) f:ℝ) * δ) := by
  have he (i : ι) : (cornerCost j X i:ℝ) / d ≤ 6 * δ := by
    rw [cornerCost,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,
      add_div,mul_div_assoc]
    linarith [hc i]
  obtain ⟨r,Y,hr,hu,hb,hy,hj,h⟩ := orient_cost j hd hx
  refine ⟨r,Y,hr,hu,hb,hy,hj,fun f => (h f).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((occurrence_control he f).trans_eq (by ring))) (by norm_num)

theorem joint_defects (N : κ → Bool → ℕ) (t : κ → Bool → ℚ) (ε : ℚ)
    (h : κ → Expr ι) (X : Table (JointVars ι κ) d) {δ : ℝ}
    (hδ : ∀ i, ((eval X (jointTests N t ε h i)).rank:ℝ) / d ≤ δ) :
    (signDefect imaginaryUnit X:ℝ) / d ≤ δ ∧
    ∀ i, (crossingDefect imaginaryUnit X i:ℝ) / d ≤ δ := by
  refine ⟨?_,fun i => ?_⟩
  · simpa only [signDefect,joint_square] using hδ (.inr (.inl ()))
  · simpa only [crossingDefect,joint_cross] using hδ (.inr (.inr i))

end BoundaryDomains.Moment
