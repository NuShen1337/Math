import Theoretical.Foundations.TapeComposition.TapeInstruction

/-! # Simulation for the original number of transitions, including the return jump -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {K J Λ L σ V : Type} {Γ : K → Type} {Δ : J → Type}
variable (R : Relocation Γ Λ σ Δ L V)
variable [DecidableEq K] [DecidableEq J]

theorem Relocation.execution (hw : Function.Injective R.wire)
    (hr : ∀ x, R.read (R.pack x) = x)
    (p : Λ → Stmt Γ Λ σ) (q : L → Stmt Δ L V)
    (hq : ∀ a, q (R.tag a) = R.translate (p a))
    (c d : Cfg Γ Λ σ) (n : ℕ)
    (h : (flip bind (step p))^[n] (some c) = some d) :
    (flip bind (step q))^[n] (some (R.lift c)) = some (R.lift d) := by
  induction n generalizing c with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    cases h
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨_|a,x,s⟩
    · change (flip bind (step p))^[n] none = some d at h
      have he : flip bind (step p) none = none := rfl
      rw [Function.iterate_fixed he n] at h
      contradiction
    · change (flip bind (step p))^[n] (some (stepAux (p a) x s)) = some d at h
      change (flip bind (step q))^[n]
        (some (stepAux (q (R.tag a)) (R.pack x) (R.stacks s))) = _
      rw [hq,R.instruction hw hr]
      exact ih _ h

end BoundaryDomains.FiniteTape
