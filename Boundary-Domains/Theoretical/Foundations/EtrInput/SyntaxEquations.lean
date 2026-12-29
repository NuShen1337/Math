import Statement.Foundations.EtrInput.BinaryEquations
import Theoretical.Foundations.FiniteDecision.ExpressionCode

/-! # Polynomial equations under the change to free binary names -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem name_unique : Function.Injective keyCode := by
  intro k t h
  exact (key_prefix.mp (congrArg (fun s : Bits => s ++ []) h)).1

theorem evaluate (p : Term) (x : Bits → ℝ) :
    (rewrite p).eval x = p.evaluate (x ∘ keyCode) := by
  induction p with
  | coord i => rfl
  | const q => rfl
  | plus _ _ h g | times _ _ h g => simp only [rewrite,Arithmetic.eval,h,g,Term.evaluate]

theorem equation_iff (p : Term) : ZeroExists p ↔ root (rewrite p) := by
  constructor
  · rintro ⟨x,hx⟩
    let v := x ∘ Function.invFun keyCode
    have he : v ∘ keyCode = x := by
      funext k
      exact congrArg x (Function.leftInverse_invFun name_unique k)
    exact ⟨v,by rw [evaluate,he,hx]⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,(evaluate p v).symm.trans hv⟩

theorem text_prefix {a b : Arithmetic} {u v : Bits} :
    text a ++ u = text b ++ v → a = b ∧ u = v := by
  induction a generalizing b u v with
  | variableName i => cases b <;> simp [text,field_prefix]
  | rational q => cases b <;> simp [text,rat_prefix]
  | addition _ _ hl hr | product _ _ hl hr =>
    cases b <;> simp [text,List.append_assoc]
    intro h
    have hx := hl h
    have hy := hr hx.2
    simp [hx.1,hy.1,hy.2]

theorem text_injective : Function.Injective text := by
  intro a b h
  exact (text_prefix (congrArg (fun s : Bits => s ++ []) h)).1

end BoundaryDomains.EtrInput
