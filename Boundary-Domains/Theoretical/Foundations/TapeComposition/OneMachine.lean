import Theoretical.Foundations.TapeComposition.PolynomialSplice
import Theoretical.Foundations.FiniteTape.SupportedReduction

/-! # Collapsing any fixed chain of finite-stack reductions -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

open FiniteTest

theorem compose_binary {A B D : Type} {u : A → List Bool} {v : B → List Bool}
    {w : D → List Bool} {f : A → B} {g : B → D}
    (U : Nonempty (TM2ComputableInPolyTime u v f))
    (V : Nonempty (TM2ComputableInPolyTime v w g)) :
    ∃ W : TM2ComputableInPolyTime u w (g ∘ f), ∀ i, Finite (W.tm.Γ i) := by
  obtain ⟨M,_,hm⟩ := finite_machine U.some
  obtain ⟨N,_,hn⟩ := finite_machine V.some
  exact compose_machine M N hm hn

theorem collapse {P Q : Problem} (h : ReducesWithFiniteStacks P Q) :
    ∃ f : P.Input → Q.Input, (∃ W : TM2ComputableInPolyTime P.write Q.write f,
      ∀ i, Finite (W.tm.Γ i)) ∧ ∀ x, P.yes x ↔ Q.yes (f x) := by
  induction h with
  | refl =>
    refine ⟨id,⟨idComputableInPolyTime P.write,fun _ => ?_⟩,fun _ => Iff.rfl⟩
    exact inferInstanceAs (Finite Bool)
  | tail _ hq ih =>
    obtain ⟨f,⟨M,hm⟩,hf⟩ := ih
    obtain ⟨_,_,g,⟨N,hn⟩,hg⟩ := hq
    exact ⟨g ∘ f,compose_machine M N hm hn,fun x => (hf x).trans (hg (f x))⟩

theorem collapse_step {P Q : Problem} (h : ReducesWithFiniteStacks P Q)
    (hq : Function.Injective Q.write) : Step P Q := by
  obtain ⟨f,hm,hf⟩ := collapse h
  refine ⟨?_,hq,f,hm,hf⟩
  clear hm hf f
  induction h with
  | refl => exact hq
  | tail _ hq' ih => exact ih hq'.1

theorem single_iff {P Q : Problem} (hq : Function.Injective Q.write) :
    Reduces P Q ↔ Step P Q := by
  rw [pipeline_iff]
  exact ⟨fun h => collapse_step h hq, fun h => Relation.ReflTransGen.single h⟩

end BoundaryDomains.FiniteTape
