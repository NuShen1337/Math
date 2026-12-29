import Theoretical.Inverse.FreeFrame.ColumnRange
import Theoretical.Inverse.FreeFrame.ColumnForm
import Theoretical.Inverse.Averages.TwoPhases

/-! # Peeling off one block without assuming injectivity of the remainder -/

noncomputable section
namespace BoundaryDomains.Column

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {b d : ℕ} {Y : Table (Fin b) d} {P Q : Square d}

theorem split (hb : 0 < b) (Y : Table (Fin (b+1)) d) (h : ∑ i, (Y i)ᴴ * Y i = 1) :
    ∃ (P Q : unitary (Square d)) (Z : Table (Fin b) d),
      (∑ i, (Z i)ᴴ * Z i = 1) ∧ halfSum P.val Q.val = Y 0 ∧
        ∀ i, Z i * halfDiff P.val Q.val = Y i.succ := by
  obtain ⟨P,Q,he⟩ := two_phases (block_norm h 0)
  have hp : halfSum P.val Q.val = Y 0 := by
    rw [halfSum,he,smul_smul]
    norm_num
  have hh := parts P.property Q.property
  rw [hp] at hh
  rw [Fin.sum_univ_succ] at h
  have ht : ∑ i : Fin b, (Y i.succ)ᴴ * Y i.succ =
      (halfDiff P.val Q.val)ᴴ * halfDiff P.val Q.val := add_left_cancel (h.trans hh.symm)
  obtain ⟨Z,hz,he'⟩ := full_stack (Y := fun i : Fin b => Y i.succ) hb ht
  exact ⟨P,Q,Z,hz,hp,he'⟩

theorem assemble (p : Fin b → Expr V) (X : Table (Bool ⊕ V) d)
    (hx : Feasible .complex X)
    (h : ∑ i, (eval (X ∘ Sum.inr) (p i))ᴴ * eval (X ∘ Sum.inr) (p i) = 1) :
    ∑ i, (eval X (extend p i))ᴴ * eval X (extend p i) = 1 := by
  rw [Fin.sum_univ_succ,eval_zero]
  simp_rw [eval_succ]
  rw [right_gram (fun i => eval (X ∘ Sum.inr) (p i)) h]
  exact parts (hx _).1 (hx _).1

end BoundaryDomains.Column
