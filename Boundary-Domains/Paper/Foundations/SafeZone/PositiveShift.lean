import Statement.Foundations.SafeZone.ZoneTests
import Paper.Foundations.EffectiveCuts.UniversalCut

/-! # Clipping all rational comparisons at a prescribed positive offset -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem clip_upper {x y s δ : ℝ} (hs : 0 < s) (hd : 0 ≤ δ) :
    max 0 (δ + s*(x-y)) ≤ δ ↔ x ≤ y := by
  rw [max_le_iff,and_iff_right hd]
  constructor
  · intro h
    by_contra! hn
    linarith [mul_pos hs (sub_pos.mpr hn)]
  · intro h
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr h)]

theorem clip_lower {x y s δ : ℝ} (hs : 0 < s) (hd : 0 < δ) :
    δ ≤ max 0 (δ + s*(x-y)) ↔ y ≤ x := by
  rw [le_max_iff,or_iff_right hd.not_ge]
  constructor
  · intro h
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg hs (sub_neg.mpr hn)]
  · intro h
    linarith [mul_nonneg hs.le (sub_nonneg.mpr h)]

theorem UnitGraph.shifted_tests (U : UnitGraph) {δ : ℚ} (hd : 0 < δ) :
    ManyOne Low (U.atMost δ) ∧ ManyOne High (U.atLeast δ) ∧ ManyOne Perfect (U.atValue δ) := by
  obtain ⟨Y,_,s,hy,_,_,he⟩ := U.cut hd.le
    (Run.fst : Run Zero (fun p : Threshold => p.1)) Run.snd (.const 0)
  have hv (p : Threshold) :
      (Low p ↔ (Y p).v ≤ (δ:ℝ)) ∧ (High p ↔ (δ:ℝ) ≤ (Y p).v) := by
    obtain ⟨hs,_,_,_,_,hf⟩ := he p
    have hp : 0 < (s p:ℝ) := by exact_mod_cast hs
    have hd' : 0 < (δ:ℝ) := Rat.cast_pos.mpr hd
    rw [hf]
    exact ⟨(clip_upper hp hd'.le).symm,(clip_lower hp hd').symm⟩
  refine ⟨⟨Y,hy,fun p => ?_⟩,⟨Y,hy,fun p => ?_⟩,⟨Y,hy,fun p => ?_⟩⟩
  · exact (hv p).1.trans (and_iff_right (he p).2.1).symm
  · exact (hv p).2.trans (and_iff_right (he p).2.1).symm
  · rw [atValue,and_iff_right (he p).2.1,Perfect,le_antisymm_iff,
      le_antisymm_iff (a:=(Y p).v)]
    exact and_congr (hv p).1 (hv p).2

end BoundaryDomains.Effective
