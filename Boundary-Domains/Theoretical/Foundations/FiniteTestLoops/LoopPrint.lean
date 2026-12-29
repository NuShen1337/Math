import Statement.Foundations.FiniteTestLoops.LoopWord
import Theoretical.Foundations.FiniteTestLoops.LoopTotal

/-! # Recovering every output position from its register test -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem run_eq {e w : A → List Bool} {c d : Code}
    (hc : ∀ a, c.eval (base e a) = (w a).length)
    (hd : ∀ a : A × ℕ, d.eval (extend (base e) a) =
      marker (fun u : A × ℕ => (w u.1)[u.2]? = some true) a)
    (a : A) : Printer.run ⟨c,d⟩ (e a) = w a := by
  unfold Printer.run
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hc a
  intro i hi ht
  rw [List.getElem_ofFn]
  have he := hd (a,i)
  simp only [extend,base,marker,List.getElem?_eq_getElem ht,Option.some.injEq] at he
  dsimp only
  rw [he]
  cases (w a)[i] <;> simp

end BoundaryDomains.Bounded
