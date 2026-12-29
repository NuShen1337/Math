import Theoretical.Foundations.TapeComposition.RelocatedStacks

/-! # One relocated instruction tree uses one transition -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {K J Λ L σ V : Type} {Γ : K → Type} {Δ : J → Type}
variable (R : Relocation Γ Λ σ Δ L V)
variable [DecidableEq K] [DecidableEq J]

theorem Relocation.instruction (hw : Function.Injective R.wire)
    (hr : ∀ x, R.read (R.pack x) = x) (p : Stmt Γ Λ σ) (a : σ) (s : ∀ i, List (Γ i)) :
    stepAux (R.translate p) (R.pack a) (R.stacks s) = R.lift (stepAux p a s) := by
  induction p generalizing a s with
  | push i f q ih =>
    rw [Relocation.translate,stepAux,stepAux,hr,R.stacks_at hw,← ih,R.stacks_update hw,
      List.map_cons]
  | peek i f q ih =>
    rw [Relocation.translate,stepAux,stepAux,hr,R.stacks_top hw,ih]
  | pop i f q ih =>
    rw [Relocation.translate,stepAux,stepAux,hr,R.stacks_top hw,← ih,R.stacks_update hw,
      R.stacks_at hw,← List.map_tail]
  | load f q ih => rw [Relocation.translate,stepAux,stepAux,hr,ih]
  | branch f p q hp hq =>
    rw [Relocation.translate,stepAux,stepAux,hr]
    cases f a
    · exact hq _ _
    · exact hp _ _
  | goto f =>
    rw [Relocation.translate,stepAux,stepAux,hr]
    rfl
  | halt =>
    simp only [Relocation.translate,TM2.stepAux.eq_7,Relocation.lift,Relocation.jump]
    cases R.exit <;> rfl

end BoundaryDomains.FiniteTape
