import Theoretical.Foundations.Denominators.RangeDistance
import Theoretical.Foundations.Denominators.ClearAdjugate
import Theoretical.Foundations.Denominators.GridEntries

/-! # One integral column matrix for each real projection -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem grid_projection (hd : 0 < d) (hη : 0 < η) (ht : η ≤ 1)
    (hp : IsProjection P) (hf : Entries .real P) :
    ∃ (Q : Square d) (b : ℕ), IsProjection Q ∧ Entries .rational Q ∧ Q.rank = P.rank ∧
      ‖P-Q‖ ≤ η/8 ∧ 0 < b ∧ b ≤ (2*grid d η)^(2*P.rank) ∧
      ∀ i j, ∃ a : ℤ, (b:ℂ)*Q i j = (a:ℂ) := by
  have hr : P.rank ≤ d := (rank_le_card_height P).trans_eq (Fintype.card_fin _)
  obtain ⟨A,hA,ha,he⟩ := real_basis hp hf
  let W := rounded (grid d η) A
  have hg := grid_error hr hA hd hη
  have hu := integral_injective ha (hg.trans (by linarith : η/16 ≤ 1/2))
  obtain ⟨b,hb,hs,hc⟩ := clear_grid W hu (rounded_size hr hA ha hd hη ht)
  have hv := normalized_distance ha he hp (grid_pos hd hη) hg (by linarith) hu
  exact ⟨columnProjection (integral W),b,columnProjection_proj _ hu,
    Coeff.projected (integral_field W),(columnProjection_rank _ hu).trans (Fintype.card_fin _),
    hv.trans (by linarith),hb,hs,hc⟩

theorem product_error {U V : Square d} (hp : IsProjection P) (hv : IsProjection V)
    (h : ‖P-Q‖ ≤ η/8) (g : ‖U-V‖ ≤ η/8) :
    ‖P*U-Q*V‖ ≤ η/4 := by
  have hp' := (norm_mul_le P (U-V)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le_one).trans g)
  have hv' := (norm_mul_le (P-Q) V).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv.norm_le_one).trans h)
  rw [show P*U-Q*V = P*(U-V)+(P-Q)*V by rw [mul_sub,sub_mul];abel]
  exact (norm_add_le _ _).trans ((add_le_add hp' hv').trans (by linarith))

end BoundaryDomains.GridCost
