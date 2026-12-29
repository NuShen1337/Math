import Theoretical.Foundations.FiniteTestPatterns.WordRegister

/-! # Reading the row tag including the null row -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

theorem list_chooser :
    Known (extend (base (listInput I W).word))
      (fun x => x.1.kind ((listInput I W).read x.1 x.2)) := by
  intro i
  have hf : Pull (base (listInput I W).word)
      (extend (base (listInput I W).word)) Prod.fst := Pull.up
  apply (reads_one hf Quick.index (Quick.const ((Fintype.equivFin (Option I)) i).val)).ext
  intro a
  dsimp only
  rw [read_at]
  exact a.1.at_rule a.2 i

end BoundaryDomains.Bounded
