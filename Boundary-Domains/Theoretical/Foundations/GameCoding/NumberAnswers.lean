import Statement.Foundations.GameCoding.GameGraphCode

/-! # Inverse formula for a nonzero answer index -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem number_none (m n : ℕ) : (number m n none).val = 0 := by
  rfl

theorem number_positive (x : Fin m) (a : Fin n) : 0 < (number m n (some (x,a))).val := by
  exact Nat.succ_pos _

theorem number_decode (x : Fin m) (a : Fin n) :
    ((number m n (some (x,a))).val-1) / n = x.val ∧
    ((number m n (some (x,a))).val-1) % n = a.val := by
  have he := finProdFinEquiv.symm_apply_apply (x,a)
  exact ⟨congrArg (fun u : Fin m × Fin n => u.1.val) he,
    congrArg (fun u : Fin m × Fin n => u.2.val) he⟩

theorem Games.question_index (H : Games) (e) (x : Fin (H.questions e)) (a : Fin (H.answers e)) :
    H.q e (number _ _ (some (x,a))).val = x.val := by
  exact (number_decode x a).1

theorem Games.answer_index (H : Games) (e) (x : Fin (H.questions e)) (a : Fin (H.answers e)) :
    H.a e (number _ _ (some (x,a))).val = a.val := by
  exact (number_decode x a).2

end BoundaryDomains.Effective
