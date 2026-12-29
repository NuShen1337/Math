import Paper.Bounds.Weights.RowCopies
import Paper.Bounds.WorstCase.InstanceBounds

/-! # The comparison constants depend only on the efficiency of the input -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem parameter (hk : 0 < k) (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (ht : t = (k:ℝ)*d/B.trace) : 0 < B.trace ∧ 1 ≤ t ∧ t ≤ k := by
  have h := weight_trace hk hb hd
  have hp := hd'.trans_le h
  have hn : 0 ≤ (k:ℝ)*d - B.trace := by
    rw [← copy_count hd hw]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [ht]
  exact ⟨hp,(one_le_div hp).mpr (sub_nonneg.mp hn),
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left h (by positivity))⟩

theorem weighted_scale (ht : t = (k:ℝ)*d/B.trace) (ht' : 1 ≤ t)
    (htr : 0 < B.trace) (he : 0 ≤ ε) :
    (r:ℝ)*window t ε/(1+24*4000*20) ≤
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d-B.trace)*(24*4000*20*ε)) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht'
  have hkd := (eq_div_iff htr.ne').mp ht
  have h₁ : window t ε ≤ t ∧ window t ε*ε ≤ 1 := by
    unfold window
    split
    · next h => simp [h]
    · next h =>
      have hp := he.lt_of_ne (Ne.symm h)
      exact ⟨min_le_left _ _,(le_div_iff₀ hp).mp (min_le_right _ _)⟩
  have h₂ : window t ε * (1+(t-1)*(24*4000*20*ε)) ≤ t*(1+24*4000*20) := by
    have h := mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.mpr ht')
    linarith [h₁.1]
  have h₃ : 0 ≤ t-1 := sub_nonneg.mpr ht'
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (r:ℝ)*B.trace by positivity)
  rw [mul_assoc (r:ℝ) k d,← hkd]
  have h₅ : 0 ≤ t*B.trace-B.trace := sub_nonneg.mpr (le_mul_of_one_le_left htr.le ht')
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem exact_cost {G : Test (↥(labels w)) 2 21}
    (X : Frames K n (fun _ : ↥(labels w) => r)) (hx : Ortho X) (he : 0 ≤ ε) :
    gramCost G X ε ≤ n := by
  exact GramFits.cost (Y := X) ⟨hx,fun _ _ _ => ⟨fun _ => rfl,by rwa [sub_self,norm_zero]⟩⟩

theorem matching_upper (G : Test (↥(labels w)) 2 21)
    (X : Frames K n (fun _ : ↥(labels w) => r)) (hx : Ortho X) (hr : 0 < r)
    (hA : 0 ≤ A) (hn : (n:ℝ) ≤ A*r*t) (ht : 1 ≤ t) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (gramCost G X ε:ℝ) ≤ (A+173)*r*window t ε := by
  have hl : (gramCost G X ε:ℝ) ≤ (A+173)*r*t := by
    have h : 0 ≤ t := by linarith
    exact (Nat.cast_le.mpr (exact_cost X hx he)).trans (hn.trans (by gcongr; linarith))
  unfold window
  split
  · exact hl
  · next h =>
    have hp := he.lt_of_ne (Ne.symm h)
    rcases min_choice t (1/ε) with hi|hi <;> rw [hi]
    · exact hl
    have hi' := (one_le_div hp).mpr he'
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
    have hu := Nat.cast_le (α := ℝ) |>.mpr (gram_budget G hx (fun _ => le_rfl) hp)
    refine hu.trans ?_
    push_cast
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    calc
      _ ≤ (2:ℝ)*r*43*(1/ε+1/ε)+r*(1/ε) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hi' _) (by positivity))
          (one_le_mul_of_one_le_of_one_le hr' hi')
      _ = (173:ℝ)*r*(1/ε) := by ring
      _ ≤ _ := by gcongr; linarith

end BoundaryDomains.Bounds.Weighted
