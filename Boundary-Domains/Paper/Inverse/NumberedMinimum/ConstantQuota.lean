import Statement.Inverse.NumberedMinimum.ClippingPrinter
import Paper.Inverse.Programs.CyclicDivision
import Paper.Inverse.NumberedMinimum.IsolatedShift
import Paper.Inverse.NumberedMinimum.NumberedCharge

/-! # Rational thresholds with an explicit integer shift -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Program Short Compiler Compiler.SharpCode
open scoped Classical

variable {V J : Type} {A B : Diagram} {d n : ℕ} {z : ℝ}

theorem priced_ones (F : Coeff) (k : ℕ) (hd : 0 < d) (hz : 0 ≤ z) (ht : z < 1) :
    price F (ones k) d z = k := by
  obtain ⟨X,_,he⟩ := price_attained F (ones k) d z
  rw [← he]
  have h := (projection_one d).badCount hz ht
  simp [numerator,ones,eval,h,mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem ones_value (F : Coeff) (k : ℕ) :
    best F (ones k) 0 = k ∧ limiting F (ones k) = k := by
  have he (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) : best F (ones k) t = k :=
    le_antisymm ((best_le _ _ _ one_pos).trans_eq (priced_ones F k one_pos ht ht'))
      (le_best fun _ hd => (priced_ones F k hd ht ht').ge)
  have h₀ := he _ le_rfl zero_lt_one
  refine ⟨h₀,le_antisymm (limiting_le fun _ ht =>
    (best_antitone _ _ le_rfl ht.le).trans_eq h₀) ?_⟩
  rw [← he (1/2) (by norm_num) (by norm_num)]
  exact best_le_limiting _ _ (by norm_num)

theorem scalar_fraction (t : ℚ) (ht : 0 ≤ t) :
    ((↑(t.num.toNat * (t.den-1)):ℝ) / t.den) = t.num.toNat - (t:ℝ) := by
  have h : (t:ℝ) = (t.num.toNat:ℝ)/t.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht)).symm
  have hb := t.den_pos
  rw [h,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_one]
  field_simp

theorem constant_spec (t : ℚ) (ht : 0 ≤ t) :
    let Z := constantGraph t
    strict .complex Z.1.G.Adj = Z.2 + (t:ℝ) ∧ soft .complex Z.1.G.Adj = Z.2 + (t:ℝ) := by
  let S := constantList t
  let n := t.num.toNat * (t.den-1)
  have he : best .complex S.expr 0 = t.num.toNat - (t:ℝ) := by
    change best .complex (divide (ones n) t.den) 0 = _
    rw [strict_division _ _ t.den_pos,(ones_value _ _).1]
    exact scalar_fraction t ht
  have hf : limiting .complex S.expr = t.num.toNat - (t:ℝ) := by
    change limiting .complex (divide (ones n) t.den) = _
    rw [limiting_division _ _ t.den_pos,(ones_value _ _).2]
    exact scalar_fraction t ht
  obtain ⟨_,ha,hb⟩ := S.complex_ledger
  obtain ⟨hc,hd⟩ := S.diagram.extra_endpoints t.num.toNat
  rw [he] at ha
  rw [hf] at hb
  refine ⟨hc.trans ?_,hd.trans ?_⟩
  · change _ = (S.quota:ℝ) + (t:ℝ)
    linarith
  · change _ = (S.quota:ℝ) + (t:ℝ)
    linarith

end BoundaryDomains.CodeGraph
