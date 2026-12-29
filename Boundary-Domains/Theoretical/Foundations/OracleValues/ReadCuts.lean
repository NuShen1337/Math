import Theoretical.Foundations.OracleValues.ReadCompare

/-! # Computing an approximation by enclosing a real between rational cuts -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u : A → ℝ}

theorem measure_cuts
    (hl : Lists X (fun p : A × ℚ => (p.2 : ℝ) < u p.1))
    (hh : Lists X (fun p : A × ℚ => u p.1 < (p.2 : ℝ))) :
    Measures X u := by
  let R (p : (A × ℕ) × ℚ) := (p.2 : ℝ) < u p.1.1 ∧
    u p.1.1 < ((p.2 + (1/2 : ℚ)^p.1.2 : ℚ) : ℝ)
  have hr : Lists X R := (hl.comp (Run.fst.left.pair Run.snd)).and
    (hh.comp (Run.fst.left.pair (Run.snd.qadd
      ((Run.const (1/2:ℚ)).qpow Run.fst.right))))
  have hex (p : A × ℕ) : ∃ q, R (p,q) := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
      (show u p.1 - (1/2:ℝ)^p.2 < u p.1 from sub_lt_self _ (by positivity))
    refine ⟨q,hq',?_⟩
    push_cast
    linarith
  obtain ⟨w,hw,ew⟩ := hr.select hex
  refine ⟨_,hw,fun a k => ?_⟩
  have h := ew (a,k)
  dsimp [R] at h
  push_cast at h
  exact (abs_le.mpr ⟨by linarith,by linarith [show 0 < (1/2:ℝ)^k by positivity]⟩)

theorem measures_iff_cuts :
    Measures X u ↔ Lists X (fun p : A × ℚ => (p.2 : ℝ) < u p.1) ∧
      Lists X (fun p : A × ℚ => u p.1 < (p.2 : ℝ)) := by
  exact ⟨fun h => ⟨h.lower,h.upper⟩,fun h => measure_cuts h.1 h.2⟩

end BoundaryDomains.Effective
