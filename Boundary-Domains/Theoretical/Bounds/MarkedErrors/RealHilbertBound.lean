import Mathlib.Algebra.Order.Star.Real
import Theoretical.Bounds.Weights.GramLower

/-! # The operator norm is bounded by the sum of squared real entries after squaring -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {k l : ℕ} {r : V → ℕ}

theorem real_trace_dominates {X : Block ℝ m m} (h : X.PosSemidef) : ‖X‖ ≤ X.trace := by
  have ht : X.trace = ∑ i, h.1.eigenvalues i := by
    rw [h.1.trace_eq_sum_eigenvalues]
    simp
  have hn : 0 ≤ ∑ i, h.1.eigenvalues i := sum_nonneg fun i _ => h.eigenvalues_nonneg i
  rw [ht]
  conv_lhs => rw [h.1.spectral_theorem,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  change ‖(h.1.eigenvalues i:ℝ)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg i)]
  exact single_le_sum (f:=h.1.eigenvalues) (fun j _ => h.eigenvalues_nonneg j) (mem_univ _)

theorem real_hilbert_bound (X : Block ℝ m n) : ‖X‖^2 ≤ ∑ j, ∑ i, ‖X i j‖^2 := by
  rw [sq,← l2_opNorm_conjTranspose_mul_self,← energy_entries]
  exact real_trace_dominates (posSemidef_conjTranspose_mul_self X)

theorem entry_estimate {X : Block ℝ m n} (hb : 0 ≤ b) (h : ∀ i j, |X i j| ≤ b) :
    ‖X‖ ≤ Real.sqrt ((m:ℝ)*n) * b := by
  have he := (real_hilbert_bound X).trans (sum_le_sum fun j _ => sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ((Real.norm_eq_abs _).le.trans (h i j)) 2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact he.trans_eq (by ring)

end BoundaryDomains.Bounds.Anchor
