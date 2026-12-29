import Theoretical.Inverse.Shortening.ShortList
import Theoretical.Inverse.Programs.HSModel

/-! # Shortening at a fixed order and at the limiting cost -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem transport_limit [Fintype I] [Fintype J] {L : I → Expr V} {R : J → Expr W}
    {C : ℝ} (hc : 0 < C)
    (h : ∀ (d : ℕ) (t : ℝ), 0 ≤ t → price F L d (C*t) ≤ price F R d t) :
    limiting F L ≤ limiting F R := by
  refine limiting_le fun t ht => ?_
  have hu := div_pos ht hc
  refine le_trans ?_ (best_le_limiting _ _ hu)
  refine le_best fun d hd => (best_le _ _ _ hd).trans ?_
  simpa only [mul_div_cancel₀ _ hc.ne'] using h d (t/C) hu.le

variable [Fintype J] (L : J → Expr V)

theorem read_price [IndexOrder J] (F : Coeff) (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    price F L d (factor L*t) ≤ price F (shorten L) d t := by
  obtain ⟨Z,hz,he⟩ := price_attained F (shorten L) d t
  obtain ⟨X,hx,h⟩ := short_input L hz ht
  rw [← he]
  exact (price_le _ _ hx).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

theorem build_price [IndexOrder J] (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    price .complex (shorten L) d (factor L*t) ≤ price .complex L d t := by
  obtain ⟨X,hx,he⟩ := price_attained .complex L d t
  obtain ⟨Z,hz,h⟩ := short_extension L hx ht
  rw [← he]
  exact (price_le _ _ hz).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

theorem strict_price [IndexOrder J] (d : ℕ) : price .complex (shorten L) d 0 = price .complex L d 0 := by
  apply le_antisymm
  · simpa using build_price L d 0 le_rfl
  · simpa using read_price L .complex d 0 le_rfl

theorem same_limit [IndexOrder J] : limiting .complex (shorten L) = limiting .complex L := by
  have h := zero_lt_one.trans_le (factor_one L)
  exact le_antisymm (transport_limit h (build_price L)) (transport_limit h (read_price L .complex))

theorem same_hs [IndexOrder J] : Nonempty (HSModel .complex (shorten L)) ↔ Nonempty (HSModel .complex L) := by
  rw [← limiting_iff_model,← limiting_iff_model,same_limit]

end BoundaryDomains.Short
