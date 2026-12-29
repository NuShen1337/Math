import Theoretical.Foundations.FiniteTestLoops.LoopMath

/-! # Boolean operations and change of parameters -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Test.ext (hp : Test S p) (he : ∀ a, p a ↔ q a) : Test S q := by
  rw [← funext (fun a => propext (he a))]
  exact hp

theorem Test.asNat (hp : Test S p) : Quick S (marker p) :=
  hp

theorem Test.up (hp : Test S p) : Test (extend S) (fun a => p a.1) :=
  hp.asNat.up

theorem Test.comp (hp : Test S p) (hf : Pull S T f) : Test T (fun b => p (f b)) :=
  hp.asNat.comp hf

theorem Test.bool (b : Bool) : Test S (fun _ => b) :=
  Quick.const _

theorem Test.not (hp : Test S p) : Test S (fun a => ¬p a) := by
  apply ((Quick.const 1).sub hp.asNat).ext
  intro a
  by_cases h : p a <;> simp [marker,h]

theorem Test.and (hp : Test S p) (hq : Test S q) : Test S (fun a => p a ∧ q a) := by
  apply (hp.asNat.mul hq.asNat).ext
  intro a
  by_cases h : p a <;> simp [marker,h]

theorem Test.or (hp : Test S p) (hq : Test S q) : Test S (fun a => p a ∨ q a) := by
  exact (hp.not.and hq.not).not.ext (fun a => by tauto)

theorem Test.imp (hp : Test S p) (hq : Test S q) : Test S (fun a => p a → q a) := by
  exact (hp.not.or hq).ext (fun a => by tauto)

theorem Test.iff (hp : Test S p) (hq : Test S q) : Test S (fun a => p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).ext (fun _ => iff_iff_implies_and_implies.symm)

theorem Quick.le (hx : Quick S x) (hy : Quick S y) : Test S (fun a => x a ≤ y a) :=
  (hy.lt hx).not.ext (fun _ => not_lt)

theorem Quick.nz (hx : Quick S x) : Test S (fun a => x a ≠ 0) :=
  (hx.eq (.const 0)).not

end BoundaryDomains.Bounded
