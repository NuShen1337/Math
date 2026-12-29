import Theoretical.Foundations.OracleValues.ReadCuts
import Theoretical.Foundations.Oracle.Halting

/-! # Approximating a real from its enumerable lower cut -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A : Type} [Alphabet A] {u : A → ℝ}

theorem jump_from_lower (hl : Lists Zero (fun p : A × ℚ => (p.2 : ℝ) < u p.1)) :
    Measures jump u := by
  have hk : Lists jump (fun p : (A × ℚ) × ℚ =>
      p.2 < p.1.2 ∧ ¬(p.2:ℝ) < u p.1.1) :=
    (Run.snd.qlt Run.fst.right).lists.and
      (hl.jump_decides.not.lists.comp (Run.fst.left.pair Run.snd))
  refine measure_cuts hl.lift (hk.exists_code.ext ?_)
  intro p
  constructor
  · rintro ⟨r,hr,hn⟩
    exact lt_of_le_of_lt (le_of_not_gt hn) (by exact_mod_cast hr)
  · intro h
    obtain ⟨r,hu,hr⟩ := exists_rat_btwn h
    exact ⟨r,by exact_mod_cast hr,not_lt.mpr hu.le⟩

end BoundaryDomains.Effective
