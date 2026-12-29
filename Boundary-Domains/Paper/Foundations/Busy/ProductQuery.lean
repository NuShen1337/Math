import Paper.Foundations.Busy.WindowWitness
import Theoretical.Foundations.Busy.FiniteChoice
import Theoretical.Foundations.Busy.SizeSignal

/-! # The halting oracle computes both dimension searches -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples}

theorem Separated.target_query (h : Separated F) (q : Computes Zero query) (b : Aim) :
    Computes jump (fun p : (ℕ × ℕ) × ℕ => succeeds b (F.pad p.1.1 p.1.2) p.2) := by
  have hg : Run jump (fun p : (ℕ × ℕ) × ℕ => F.pad p.1.1 p.1.2) :=
    h.toUniform.padded.lift.comp Run.fst
  have hz := b.z_run.lift.comp hg.order
  have ht : Run jump (fun p : (ℕ × ℕ) × ℕ => F.bound p.1.1 - b.slack) :=
    (h.toUniform.bound.comp Run.fst.left).qsub (.const b.slack)
  refine (q.lift.comp (hg.pair (Run.snd.pair (hz.pair ht)))).ext ?_
  intro p
  dsimp [query,succeeds]
  rw [Rat.cast_sub,F.bound_eq,h.true_score]
  exact and_congr_right (fun _ => and_iff_right (b.z_nonneg _))

theorem Separated.order_run (h : Separated F) (q : Computes Zero query) (b : Aim) :
    Run jump (fun p : ℕ × ℕ => firstOrder b (F.pad p.1 p.2)) := by
  refine minimum_run (h.target_query q b) (fun _ => h.first _ _ _) ?_
  intro p d hd
  exact Nat.sInf_le (s:={k | succeeds b (F.pad p.1 p.2) k}) hd

theorem Separated.entry_run (h : Separated F) (q : Computes Zero query) (b : Aim) :
    Run jump (fun p : ℕ × ℕ => F.entry b p.1 p.2) := by
  exact ((h.toUniform.size.lift.comp Run.fst).nle Run.snd).ite (h.order_run q b) (.const 1)

theorem Separated.maximum_run (h : Separated F) (q : Computes Zero query) (b : Aim) :
    Run jump (F.D b) := by
  exact (Run.const 1).nmax (((h.entry_run q b).comp
    (Run.snd.pair Run.fst)).sup ((Run.const 2).npow Run.id))

end BoundaryDomains.Effective
