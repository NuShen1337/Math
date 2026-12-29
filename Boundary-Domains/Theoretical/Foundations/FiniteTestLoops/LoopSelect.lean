import Theoretical.Foundations.FiniteTestLoops.LoopTests

/-! # Choosing a register or a bit by a computed condition -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Test.ite [DecidablePred p] (hp : Test S p) (hx : Quick S x) (hy : Quick S y) :
    Quick S (fun a => if p a then x a else y a) := by
  apply ((hp.asNat.mul hx).add (hp.not.asNat.mul hy)).ext
  intro a
  by_cases h : p a <;> simp [marker,h]

theorem Test.select {r : A → Prop} [DecidablePred p]
    (hp : Test S p) (hq : Test S q) (hr : Test S r) :
    Test S (fun a => if p a then q a else r a) := by
  apply ((hp.and hq).or (hp.not.and hr)).ext
  intro a
  by_cases h : p a <;> simp [h]

theorem Quick.min (hx : Quick S x) (hy : Quick S y) :
    Quick S (fun a => min (x a) (y a)) :=
  ((hx.le hy).ite hx hy).ext (fun _ => (min_def _ _).symm)

theorem Quick.max (hx : Quick S x) (hy : Quick S y) :
    Quick S (fun a => max (x a) (y a)) :=
  ((hx.le hy).ite hy hx).ext (fun _ => (max_def _ _).symm)

end BoundaryDomains.Bounded
