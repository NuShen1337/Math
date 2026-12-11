import Theoretical.Machines.BitOracle.BitValueOracleTimeModel
import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitValueOracleTime

open Turing StateTransition

/-- A phase with no oracle labels runs with its ordinary clock in a
value-oracle machine. The controller may make calls before or after it. -/
theorem quiet_phase_run (M : Machine) (oracle : List Bool → List Bool)
    {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (p : StackPhaseLink.Phase Γ Λ σ M.Γ M.Λ M.σ)
    (inj : Function.Injective p.slot) (reg : ∀ r, p.load (p.save r) = r)
    (frame : ∀ k, List (M.Γ k)) (src : Λ → TM2.Stmt Γ Λ σ)
    (code : ∀ l, M.m (p.label l) = StackPhaseLink.code p (src l))
    (quiet : ∀ l, M.calls (p.label l) = false) {a b : TM2.Cfg Γ Λ σ} {n : Nat}
    (run : Nonempty (EvalsToInTime (TM2.step src) a (some b) n)) :
    Nonempty (EvalsToInTime (M.step oracle) (StackPhaseLink.image p frame a)
      (some (StackPhaseLink.image p frame b)) n) := by
  let _ := M.kDecidableEq
  apply map_timed_run (StackPhaseLink.image p frame) _ run
  intro x y step
  obtain ⟨label, r, stk⟩ := x
  cases label with
  | none => cases step
  | some label =>
    change (if M.calls (p.label label) then _ else M.toFinTM2.step _) = _
    simp only [quiet, Bool.false_eq_true, ↓reduceIte]
    exact StackPhaseLink.embed_step p inj reg frame src M.m code step

end NPOracle.BitValueOracleTime
