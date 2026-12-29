import Theoretical.Foundations.FiniteTestFormula.WordTerms
import Theoretical.Foundations.FiniteTestLoops.WordFlatten

/-! # Printing variable-length sums as a prefix followed by the summands -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem prefix_tail (b : List Bool) (n : ℕ) :
    blocks (n+1) (fun _ => b) = b ++ blocks n (fun _ => b) := by
  unfold blocks
  rw [List.ofFn_succ,List.flatten_cons]

theorem total_code (n : ℕ) (e : ℕ → Term) :
    expressionCode (Term.total n e) = blocks n (fun _ => [true,false]) ++
      expressionCode (.const 0) ++ blocks n (fun i => expressionCode (e i)) := by
  induction n with
  | zero => simp [blocks,Term.total]
  | succ n ih =>
    rw [Term.total]
    conv_lhs => rw [expressionCode]
    rw [ih,prefix_tail,block_tail]
    simp only [List.append_assoc]

theorem Writes.total {v : A → ℕ → Term} (hn : Quick S n)
    (hv : Writes (extend S) (fun x => v x.1 x.2)) :
    Writes S (fun a => Term.total (n a) (v a)) := by
  have hp := Emit.blocks hn (Emit.literal [true,false])
  have hb := Emit.blocks hn hv
  have hc := Emit.literal (S := S) (expressionCode (.const 0))
  exact ((hp.append hc).append hb).ext (fun a => (total_code _ _).symm)

theorem Writes.fixed (d : ℕ) {v : A → ℕ → Term} (hv : ∀ i, Writes S (fun a => v a i)) :
    Writes S (fun a => Term.total d (v a)) := by
  induction d with
  | zero => exact Writes.literal (.const 0)
  | succ d ih => exact ih.plus (hv d)

end BoundaryDomains.Bounded
