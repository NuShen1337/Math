import Theoretical.Inverse.EffectivePrice.StageError
import Theoretical.Inverse.EffectivePrice.StageSum
import Theoretical.Inverse.DiscountCode.HaltingPattern

/-! # The complement of the paid sum is upper semicomputable -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Tracks.upper (h : Tracks W B x) (hb : Lists Zero B) (q : ℚ) :
    Lists Zero (fun r : ℚ => (q:ℝ)-x < r) := by
  obtain ⟨c,hc⟩ := list_code hb
  have hf : Run Zero (fun i => Nat.pair c i) := (Run.const c).npair Run.id
  have hr := stage_sum W hf
  have he : Computes Zero (fun z : ℚ × ℕ × ℕ =>
      q-W.prefixSum (fun i => seen (Nat.pair c i) z.2.2) z.2.1 < z.1) :=
    ((Run.const q).qsub (hr.comp Run.snd)).qlt Run.fst
  exact he.lists.exists_code.ext (fun r => (h.upper_iff (f:=fun i => Nat.pair c i) hc q r).symm)

end BoundaryDomains.Discount
