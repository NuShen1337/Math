import Theoretical.Foundations.FiniteTestLoops.LoopQuant

/-! # A scan through a fixed finite relation -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Test.ex_finset {I : Type} {r : A → I → Prop} (s : Finset I)
    (hr : ∀ i, Test S (fun a => r a i)) : Test S (fun a => ∃ i ∈ s, r a i) := by
  induction s using Finset.induction_on with
  | empty => exact (Test.bool false).ext (fun _ => by simp)
  | insert i s _ ih =>
    apply ((hr i).or ih).ext
    intro a
    simp

theorem Test.fixed {I : Type} [Finite I] {r : A → I → Prop}
    (hr : ∀ i, Test S (fun a => r a i)) : Test S (fun a => ∃ i, r a i) := by
  let _ := Fintype.ofFinite I
  exact (Test.ex_finset Finset.univ hr).ext (fun _ => by simp)

theorem Test.each {I : Type} [Finite I] {r : A → I → Prop}
    (hr : ∀ i, Test S (fun a => r a i)) : Test S (fun a => ∀ i, r a i) := by
  exact (Test.fixed (r := fun a i => ¬r a i) (fun i => (hr i).not)).not.ext
    (fun _ => by simp)

theorem Quick.sum_finset {I : Type} (s : Finset I) {u : A → I → ℕ}
    (hu : ∀ i, Quick S (fun a => u a i)) : Quick S (fun a => ∑ i ∈ s, u a i) := by
  induction s using Finset.induction_on with
  | empty => exact (Quick.const 0).ext (fun _ => by simp)
  | insert i s hi ih => exact ((hu i).add ih).ext (fun _ => (Finset.sum_insert hi).symm)

end BoundaryDomains.Bounded
