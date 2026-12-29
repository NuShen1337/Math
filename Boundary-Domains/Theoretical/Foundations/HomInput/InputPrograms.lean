import Statement.Foundations.HomInput.RawTargets
import Theoretical.Foundations.Oracle.SearchMachine

/-! # Converting the zero-oracle enumeration to a partial recursive domain -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Nat.Partrec Denumerable

theorem domain_of_list {p : ℕ → Prop} (hp : Lists Zero p) :
    ∃ r : ℕ →. ℕ, Partrec r ∧ ∀ i, p i ↔ (r i).Dom := by
  obtain ⟨c,hc⟩ := list_code hp
  have h : Run Zero (fun i => Nat.pair c i) := (Run.const c).npair Run.id
  refine ⟨fun i => Code.eval (ofNat Code c) (Nat.pair c i),
    Code.eval_part.comp (Computable.const _) h.computable,fun i => ?_⟩
  simpa only [Halt,execute,Nat.unpair_pair] using hc i

theorem zero_decider {p : ℕ → Prop} (hp : Computes Zero p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, f i = 0 ↔ p i := by
  exact ⟨flag p,hp.flag_run.computable,fun _ => by simp [flag]⟩

end BoundaryDomains.HomInput
