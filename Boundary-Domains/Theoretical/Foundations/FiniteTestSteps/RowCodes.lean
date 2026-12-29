import Statement.Foundations.FiniteTestSteps.IntegerBlockCode
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Finite sequences stored by nested pairing -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem skip_tail (c i : ℕ) : skip c (i+1) = skip c.unpair.2 i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [skip,ih];rfl

theorem item_all (f : Fin n → ℕ) : ∃ c, ∀ i : Fin n, item c i = f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c,he⟩ := ih (fun i => f i.succ)
    refine ⟨Nat.pair (f 0) c,fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [item,skip]
    · rw [item,Fin.val_succ,skip_tail,Nat.unpair_pair]
      exact he j

theorem item_run {c i : A → ℕ} (hc : Run Zero c) (hi : Run Zero i) :
    Run Zero (fun a => item (c a) (i a)) := by
  have hj : Run Zero (fun p : A × ℕ × ℕ => p.2.2) := Run.snd.right
  have hs := Run.loop (T := fun a => skip (c a)) hi hc hj.unpair.right fun _ _ => rfl
  exact hs.unpair.left

end BoundaryDomains.FiniteTest
