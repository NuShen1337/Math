import Theoretical.Foundations.TapeComposition.TapeExecution
import Theoretical.Foundations.TapeComposition.InterfaceWord

/-! # Two exact TM2 runs become one run in the sum of their step counts -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {M N : FinTM2} (e : N.Γ N.k₀ ≃ M.Γ M.k₁)

theorem splice_steps (x : List (M.Γ M.k₀)) (y : List (N.Γ N.k₀)) (z : List (N.Γ N.k₁))
    (m n : ℕ)
    (hm : (flip bind M.step)^[m] (some (initList M x)) = some (haltList M (y.map e)))
    (hn : (flip bind N.step)^[n] (some (initList N y)) = some (haltList N z)) :
    (flip bind (splice e).step)^[m+n] (some (initList (splice e) x)) =
      some (haltList (splice e) (z.map ((secondPort e).letters N.k₁))) := by
  have ha := (firstPort M N).execution (first_inj _ _) (fun _ => rfl)
    M.m (splice e).m (fun _ => rfl) _ _ m hm
  have hb := (secondPort e).execution (second_inj e) (fun _ => rfl)
    N.m (splice e).m (fun _ => rfl) _ _ n hn
  erw [start_port e,handoff e] at ha
  erw [end_port e] at hb
  rw [Nat.add_comm m n,Function.iterate_add_apply]
  erw [ha]
  exact hb

theorem finite_splice (ha : ∀ i, Finite (M.Γ i)) (hb : ∀ j, Finite (N.Γ j)) :
    ∀ k, Finite ((splice e).Γ k) := by
  intro k
  change Finite (symbol M N k)
  cases k with
  | inl i => exact ha i
  | inr j => exact hb j.val

end BoundaryDomains.FiniteTape
