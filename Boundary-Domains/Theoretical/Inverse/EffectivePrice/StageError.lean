import Theoretical.Inverse.EffectivePrice.FiniteStage
import Theoretical.Inverse.DiscountCode.TermPrefix
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Strict upper cuts are witnessed at finite stages -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

variable {f : ℕ → ℕ}

theorem Tracks.upper_iff (h : Tracks W B x) (hf : ∀ i, B i ↔ Halt (f i)) (q r : ℚ) :
    (q:ℝ)-x < r ↔ ∃ z : ℕ × ℕ, q-W.prefixSum (fun i => seen (f i) z.2) z.1 < r := by
  constructor
  · intro hr
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hr) (by norm_num : (1/2:ℝ)<1)
    obtain ⟨t,ht⟩ := exact_stage W hf n
    refine ⟨(n,t),?_⟩
    dsimp only
    rw [ht,← Rat.cast_lt (K:=ℝ),Rat.cast_sub]
    linarith [abs_le.mp (h.approx n)]
  rintro ⟨⟨n,t⟩,ht⟩
  have hh : (W.prefixSum (fun i => seen (f i) t) n:ℝ) ≤ (W.prefixSum B n:ℝ) :=
    by exact_mod_cast stage_le W hf n t
  rw [← Rat.cast_lt (K:=ℝ),Rat.cast_sub] at ht
  dsimp only at ht
  linarith [(h n).1]

end BoundaryDomains.Discount
