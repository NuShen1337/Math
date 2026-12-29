import Theoretical.Foundations.FiniteTestFormula.EmitSums

/-! # Scalar complex operations in the output syntax -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {u v : A → Parts}

theorem Components.add (hu : Components S u) (hv : Components S v) :
    Components S (fun a => FiniteTest.sum (u a) (v a)) :=
  ⟨hu.1.plus hv.1,hu.2.plus hv.2⟩

theorem Components.mul (hu : Components S u) (hv : Components S v) :
    Components S (fun a => prod (u a) (v a)) :=
  ⟨(hu.1.times hv.1).plus (hu.2.times hv.2).neg,(hu.1.times hv.2).plus (hu.2.times hv.1)⟩

theorem Components.conjugate (hu : Components S u) :
    Components S (fun a => FiniteTest.conj (u a)) :=
  ⟨hu.1,hu.2.neg⟩

theorem component_sum (d : ℕ) {g : A → ℕ → Parts} (h : ∀ i, Components S (fun a => g a i)) :
    Components S (fun a => csum d (g a)) := by
  constructor
  · exact Writes.fixed d (v := fun a i => (g a i).1) (fun i => (h i).1)
  · exact Writes.fixed d (v := fun a i => (g a i).2) (fun i => (h i).2)

end BoundaryDomains.Bounded
