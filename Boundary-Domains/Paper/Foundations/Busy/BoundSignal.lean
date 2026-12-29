import Paper.Foundations.Busy.BaseCheck
import Paper.Foundations.Busy.NearHit

/-! # Every eventual upper bound on the near order decides halting -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples} {Bnd : ℕ → ℕ} {a : ℕ}

theorem Separated.early_signal (h : Separated F) {e n t : ℕ}
    (he : length e ≤ n) (hn : F.N e ≤ n) (hb : F.D .near n ≤ t) :
    Halt e ↔ ∃ d ≤ t, F.test e d := by
  constructor
  · intro hx
    exact ⟨_,(first_le_maximum (generated F he hn)).trans hb,h.first_signal hn hx⟩
  · rintro ⟨_,_,hd⟩
    exact h.signal hd

theorem Separated.eventual_solver (h : Separated F) (q : Computes Zero query)
    (hb : Run X Bnd) (he : ∀ n ≥ a, F.D .near n ≤ Bnd n) : Run X jump := by
  let N := fun e => max a (max (length e) (F.N e))
  have hN : Run X N := (Run.const a).nmax (length_run.lift.nmax h.toUniform.size.lift)
  have hc := ((h.toUniform.tests q Run.fst Run.snd).lift (X:=X)).ex_le (hb.comp hN)
  have hdec : Computes X Halt := by
    refine hc.ext fun e => ?_
    have h1 : a ≤ N e := le_max_left _ _
    have h2 : max (length e) (F.N e) ≤ N e := le_max_right _ _
    exact (h.early_signal (le_of_max_le_left h2) (le_of_max_le_right h2) (he _ h1)).symm
  exact hdec

end BoundaryDomains.Effective
