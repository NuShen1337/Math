import Statement.Foundations.FiniteTestFormula.TypedTerms
import Theoretical.Foundations.FiniteTestLoops.WordPair

/-! # Arithmetic trees built from already printed subtrees -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {u v : A → Term}

theorem Writes.ext (hu : Writes S u) (he : ∀ a, u a = v a) : Writes S v := by
  rw [← funext he]
  exact hu

theorem Writes.literal (e : Term) : Writes S (fun _ => e) :=
  Emit.literal _

theorem Writes.up (hu : Writes S u) : Writes (extend S) (fun a => u a.1) :=
  Emit.up hu

theorem Writes.comp (hu : Writes S u) (hf : Pull S T f) : Writes T (fun b => u (f b)) :=
  Emit.comp (u := fun a => expressionCode (u a)) hu hf

theorem Writes.ite [DecidablePred p] (hp : Test S p) (hu : Writes S u) (hv : Writes S v) :
    Writes S (fun a => if p a then u a else v a) := by
  exact (Emit.ite hp hu hv).ext (fun a => by by_cases h : p a <;> simp [h])

theorem Writes.plus (hu : Writes S u) (hv : Writes S v) :
    Writes S (fun a => (u a).plus (v a)) :=
  ((Emit.literal [true,false]).append hu).append hv

theorem Writes.times (hu : Writes S u) (hv : Writes S v) :
    Writes S (fun a => (u a).times (v a)) :=
  ((Emit.literal [true,true]).append hu).append hv

theorem Writes.neg (hu : Writes S u) : Writes S (fun a => (u a).neg) :=
  (Writes.literal (.const (-1))).times hu

theorem Writes.square (hu : Writes S u) : Writes S (fun a => (u a).sq) :=
  hu.times hu

theorem Writes.gap (hu : Writes S u) (hv : Writes S v) :
    Writes S (fun a => (u a).gap (v a)) :=
  (hu.plus hv.neg).square

end BoundaryDomains.Bounded
