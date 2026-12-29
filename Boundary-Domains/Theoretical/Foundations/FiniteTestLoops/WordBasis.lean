import Statement.Foundations.FiniteTestLoops.LoopWord
import Theoretical.Foundations.FiniteTestLoops.LoopParam

/-! # Position tests for binary words -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

variable {u v : A → List Bool}

theorem Emit.ext (hu : Emit S u) (he : ∀ a, u a = v a) : Emit S v := by
  rw [← funext he]
  exact hu

theorem Emit.comp (hu : Emit S u) (hf : Pull S T f) : Emit T (fun b => u (f b)) :=
  ⟨hu.1.comp hf,hu.2.comp hf.lift⟩

theorem Emit.up (hu : Emit S u) : Emit (extend S) (fun a => u a.1) :=
  hu.comp Pull.up

theorem Emit.atIndex (hu : Emit S u) (hx : Quick S x) :
    Test S (fun a => (u a)[x a]? = some true) :=
  hu.2.comp (Pull.id.pair hx)

theorem Emit.replicate (hn : Quick S n) (b : Bool) :
    Emit S (fun a => List.replicate (n a) b) := by
  refine ⟨hn.ext (fun _ => List.length_replicate.symm),?_⟩
  apply ((Quick.index.lt hn.up).and (Test.bool b)).ext
  intro a
  rw [List.getElem?_replicate]
  split <;> simp_all

theorem Emit.bits (hn : Quick S n) {h : A × ℕ → Bool}
    (hh : Test (extend S) (fun i => h i)) :
    Emit S (fun a => List.ofFn fun i : Fin (n a) => h (a,i.val)) := by
  refine ⟨hn.ext (fun _ => List.length_ofFn.symm),?_⟩
  apply ((Quick.index.lt hn.up).and hh).ext
  rintro ⟨a,i⟩
  rw [List.getElem?_ofFn]
  by_cases hi : i < n a <;> simp [hi]

theorem Emit.ite [DecidablePred p] (hp : Test S p) (hu : Emit S u) (hv : Emit S v) :
    Emit S (fun a => if p a then u a else v a) := by
  refine ⟨(hp.ite hu.1 hv.1).ext (fun a => ?_), (hp.up.select hu.2 hv.2).ext (fun a => ?_)⟩
  · by_cases h : p a <;> simp [h]
  · by_cases h : p a.1 <;> simp [h]

end BoundaryDomains.Bounded
