import Paper.Foundations.EffectiveCuts.ThresholdLevels
import Paper.Foundations.EffectiveCuts.BranchValue

/-! # A pair of strict tests for a strict gap comparison -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem signed_witness (p : Threshold) :
    (p.2:ℝ) < p.1.v ↔ ∃ r : ℚ, ¬Low (p.1,r+p.2) ∧ ¬ StrictHigh (p.1,r) := by
  rw [Graph.gap]
  constructor
  · intro h
    obtain ⟨r,hl,hr⟩ := exists_rat_btwn (show p.1.A < p.1.a-p.2 by linarith)
    refine ⟨r,?_,not_le.mpr hl⟩
    change ¬p.1.a ≤ ((r+p.2:ℚ):ℝ)
    rw [not_le,Rat.cast_add]
    linarith
  · rintro ⟨r,hl,hr⟩
    change ¬p.1.a ≤ ((r+p.2:ℚ):ℝ) at hl
    change ¬(r:ℝ) ≤ p.1.A at hr
    rw [not_le,Rat.cast_add] at hl
    rw [not_le] at hr
    linarith

theorem signed_signals (hl : Lists X (fun p => ¬ Low p))
    (hs : Lists X (fun p => ¬ StrictHigh p)) :
    Lists X (fun p : Threshold => (p.2:ℝ) < p.1.v) := by
  have he : Lists X (fun z : Threshold × ℚ =>
      ¬ Low (z.1.1,z.2+z.1.2) ∧ ¬ StrictHigh (z.1.1,z.2)) :=
    (hl.comp (Run.fst.left.pair (Run.snd.qadd Run.fst.right))).and
      (hs.comp (Run.fst.left.pair Run.snd))
  exact he.exists_code.ext (fun p => (signed_witness p).symm)

end BoundaryDomains.Effective
