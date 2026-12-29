import Paper.Foundations.EffectiveCuts.StrictTest

/-! # The limiting lower comparison is universal-existential -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem high_level (q : Computes Zero query) : PiTwo High := by
  have ht : Run Zero (fun z : Threshold × ℕ => (1/2:ℚ)^z.2) :=
    (Run.const (1/2:ℚ)).qpow Run.snd
  have hr := lower_at q Run.fst.left ht (Run.fst.right.qsub ht) (fun _ => by positivity)
  apply (PiTwo.of_all hr).ext
  intro p
  change (∀ j, ((p.2 - (1/2:ℚ)^j : ℚ):ℝ) < p.1.B (((1/2:ℚ)^j:ℚ):ℝ)) ↔
    (p.2:ℝ) ≤ soft .complex p.1.G.Adj
  rw [soft_ge_dyadic]
  apply forall_congr'
  intro j
  have h := envelope_gt_iff (F:=.complex) (E:=p.1.G.Adj)
    (τ:=(p.2:ℝ)-dyadic j) (dyadic_pos j).le
  push_cast
  exact h

theorem soft_upper (q : Computes Zero query) :
    Lists jump (fun p : Graph × ℚ => p.1.a < (p.2 : ℝ)) := by
  exact (high_level q).complement.ext (fun _ => not_le)

end BoundaryDomains.Effective
