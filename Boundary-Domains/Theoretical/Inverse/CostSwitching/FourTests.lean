import Statement.Inverse.CostSwitching.SwitchCosts
import Theoretical.Inverse.Switches.ArithmeticPrice
import Theoretical.Inverse.JointCosts.SmallWindows

/-! # Four units of rational cost and a free complex scalar assignment -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

open Matrix RankCost
open scoped Matrix Matrix.Norms.L2Operator

theorem four_rational_order (hd : 0 < d) : price .rational fourQuartics d 0 = 4 := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨X,hX,he⟩ := price_attained .rational fourQuartics d 0
  have hh := full_quartic (Or.inl rfl) (hX ()).1 (hX ()).2
  rw [← he]
  simp only [numerator,fourQuartics,eval_quartic,eval,badCount_at_zero,hh,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem four_rational : best .rational fourQuartics 0 = 4 := by
  exact le_antisymm ((best_le _ _ _ one_pos).trans_eq (four_rational_order one_pos))
    (le_best fun _ hd => (four_rational_order hd).ge)

theorem four_complex_order (d : ℕ) : price .complex fourQuartics d 0 = 0 := by
  obtain ⟨T,ht,hq⟩ := complex_quartic_zero d
  have h : Feasible .complex (fun _ : Unit => T) := fun _ => ⟨ht,fun _ _ => trivial⟩
  refine le_antisymm ((price_le _ _ h).trans ?_) (price_nonneg _ _ _ _)
  simp [numerator,fourQuartics,eval_quartic,eval,hq,badCount_at_zero]

theorem four_complex : best .complex fourQuartics 0 = 0 := by
  exact le_antisymm ((best_le _ _ _ one_pos).trans_eq (four_complex_order 1))
    (best_nonneg _ _ _)

theorem four_positive (L : Curve) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → 1*L.window d ≤ t →
      price .complex fourQuartics d t = 0 := by
  filter_upwards [positive] with t ht d _ _
  exact le_antisymm ((price_antitone _ _ _ le_rfl ht.le).trans_eq (four_complex_order d))
    (price_nonneg _ _ _ _)

end BoundaryDomains.Joint
