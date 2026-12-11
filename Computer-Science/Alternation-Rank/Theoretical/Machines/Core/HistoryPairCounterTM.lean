import Theoretical.Machines.Core.HistoryPairCounterTMModel
import Theoretical.Machines.Core.FixedWidthCounterTM
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.HistoryPairCounterTM

open Turing StateTransition

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : Runs a b m) (le : m ≤ n) : Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private theorem injective (side : Bool) : Function.Injective (phase side).slot := by
  intro x y h
  cases side <;> cases x <;> cases y <;> cases h <;> rfl

private def frame (p q : List Bool) : Tapes := (config none none p q []).stk

private theorem placed_right (p q : List Bool) (l : Option FixedWidthCounterTM.Label) (r : Option Bool) (carry : List Unit) :
    StackPhaseLink.image (phase true) (frame p []) (FixedWidthCounterTM.config l r q carry) =
      config (some (l.elim (.inr (some true)) (fun j => .inl (true,j)))) r p q carry := by
  have h := StackPhaseLink.place_agrees (phase true) (injective true) (frame p []) (config none none p q carry).stk
    (FixedWidthCounterTM.config l r q carry).stk (fun k => by cases k <;> rfl)
    (fun k h => by cases k with
      | left => rfl
      | right => exact False.elim (h ⟨.digits,rfl⟩)
      | carry => exact False.elim (h ⟨.carry,rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem placed_left (p q : List Bool) (l : Option FixedWidthCounterTM.Label) (r : Option Bool) (carry : List Unit) :
    StackPhaseLink.image (phase false) (frame [] q) (FixedWidthCounterTM.config l r p carry) =
      config (some (l.elim (.inr (some false)) (fun j => .inl (false,j)))) r p q carry := by
  have h := StackPhaseLink.place_agrees (phase false) (injective false) (frame [] q) (config none none p q carry).stk
    (FixedWidthCounterTM.config l r p carry).stk (fun k => by cases k <;> rfl)
    (fun k h => by cases k with
      | left => exact False.elim (h ⟨.digits,rfl⟩)
      | right => rfl
      | carry => exact False.elim (h ⟨.carry,rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

local macro "advance_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,config,Option.isSome,Function.update] <;>
    congr <;> funext k <;> cases k <;> rfl)

private theorem rebuild_cell (p q : List Bool) (carry : List Unit) :
    step (config (some (.inr none)) none p q (()::carry)) =
      some (config (some (.inr none)) none p (false::q) carry) := by advance_step

private theorem rebuild_done (p q : List Bool) :
    step (config (some (.inr none)) none p q []) =
      some (config (some (.inl (false,.increment))) none p q []) := by advance_step

private theorem rebuild (p q : List Bool) (carry : List Unit) :
    Runs (config (some (.inr none)) none p q carry)
      (config (some (.inl (false,.increment))) none p (List.replicate carry.length false ++ q) []) (carry.length+1) := by
  induction carry generalizing q with
  | nil => exact one (rebuild_done p q)
  | cons u carry ih =>
    cases u
    have h := follow (one (rebuild_cell p q carry)) (ih (false::q))
    have prepend : List.replicate carry.length false ++ false :: q =
        List.replicate (carry.length+1) false ++ q := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    simpa [prepend,Nat.add_comm 1] using h

/-- Advance the right history, then carry into the left history on its
overflow. The two increment phases share their scratch tape. -/
theorem run_counter (p q : List Bool) (same : p.length = q.length) :
    Nonempty (EvalsToInTime machine.step (start p q) (some (final p q)) (timeBound p.length)) := by
  change Runs (start p q) (final p q) _
  have advanceQ := StackPhaseLink.embed_run (phase true) (injective true) (fun _ => rfl) (frame p [])
    FixedWidthCounterTM.instructions instructions (fun _ => rfl) (FixedWidthCounterTM.run_counter q)
  change Runs (StackPhaseLink.image (phase true) (frame p []) (FixedWidthCounterTM.config (some .increment) none q [])) _ _ at advanceQ
  rw [placed_right] at advanceQ
  cases eq : FixedWidthCounterTM.next q with
  | some z =>
    simp only [FixedWidthCounterTM.final,eq,placed_right] at advanceQ
    have stepEnd : step (config (some (.inr (some true))) (some true) p z []) = some (final p q) := by
      simp [step,TM2.step,TM2.stepAux,instructions,config,final,next,eq]
    exact widen (follow advanceQ (one stepEnd)) (by unfold timeBound; omega)
  | none =>
    simp only [FixedWidthCounterTM.final,eq,List.append_nil,placed_right] at advanceQ
    have stepCarry : step (config (some (.inr (some true))) none p [] (List.replicate q.length ())) =
      some (config (some (.inr none)) none p [] (List.replicate q.length ())) := rfl
    have zero := rebuild p [] (List.replicate q.length ())
    simp only [List.length_replicate,List.append_nil] at zero
    let z := List.replicate q.length false
    have advanceP := StackPhaseLink.embed_run (phase false) (injective false) (fun _ => rfl) (frame [] z)
      FixedWidthCounterTM.instructions instructions (fun _ => rfl) (FixedWidthCounterTM.run_counter p)
    change Runs (StackPhaseLink.image (phase false) (frame [] z) (FixedWidthCounterTM.config (some .increment) none p [])) _ _ at advanceP
    rw [placed_left] at advanceP
    have first := follow (follow advanceQ (one stepCarry)) zero
    cases ep : FixedWidthCounterTM.next p with
    | some a =>
      simp only [FixedWidthCounterTM.final,ep,placed_left] at advanceP
      have stopped : step (config (some (.inr (some false))) (some true) a z []) = some (final p q) := by
        simp [step,TM2.step,TM2.stepAux,instructions,config,final,next,eq,ep,z]
      exact widen (follow (follow first advanceP) (one stopped)) (by unfold timeBound; omega)
    | none =>
      simp only [FixedWidthCounterTM.final,ep,List.append_nil,placed_left] at advanceP
      have stopped : step (config (some (.inr (some false))) none [] z (List.replicate p.length ())) = some (final p q) := by
        simp [step,TM2.step,TM2.stepAux,instructions,config,final,next,eq,ep,z]
      exact widen (follow (follow first advanceP) (one stopped)) (by unfold timeBound; omega)

def value (p q : List Bool) : Nat := FixedWidthCounterTM.value p * 2^q.length + FixedWidthCounterTM.value q

theorem value_bound {p q : List Bool} (same : p.length = q.length) : value p q < 2^(2*q.length) := by
  have hp := FixedWidthCounterTM.value_bound p
  have hq := FixedWidthCounterTM.value_bound q
  rw [same] at hp
  unfold value
  have h := Nat.mul_le_mul_right (2^q.length) (Nat.succ_le_of_lt hp)
  have square : 2^(2*q.length) = 2^q.length*2^q.length := by rw [Nat.two_mul,Nat.pow_add]
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at h
  omega

theorem next_spec {p q a b : List Bool} (adv : next p q = some (a,b)) :
    a.length = p.length ∧ b.length = q.length ∧ value a b = value p q+1 := by
  unfold next at adv
  cases eq : FixedWidthCounterTM.next q with
  | some nextQ =>
    simp only [eq,Option.some.injEq,Prod.mk.injEq] at adv
    obtain ⟨rfl,rfl⟩ := adv
    obtain ⟨s,t⟩ := FixedWidthCounterTM.next_spec eq
    exact ⟨rfl,s,by simp [value,s,t,Nat.add_assoc]⟩
  | none =>
    have h := FixedWidthCounterTM.none_spec eq
    cases ep : FixedWidthCounterTM.next p with
    | none => simp [eq,ep] at adv
    | some nextP =>
      simp only [eq,ep,Option.map_some,Option.some.injEq,Prod.mk.injEq] at adv
      obtain ⟨rfl,rfl⟩ := adv
      obtain ⟨s,t⟩ := FixedWidthCounterTM.next_spec ep
      refine ⟨s,List.length_replicate,?_⟩
      simp [value,t,Nat.add_mul,FixedWidthCounterTM.value_zeros,Nat.add_assoc,h]

theorem none_spec {p q : List Bool} (same : p.length = q.length) (last : next p q = none) :
    value p q+1 = 2^(2*q.length) := by
  unfold next at last
  cases eq : FixedWidthCounterTM.next q with
  | some nextQ => simp [eq] at last
  | none =>
    cases ep : FixedWidthCounterTM.next p with
    | some nextP => simp [eq,ep] at last
    | none =>
      have hp := FixedWidthCounterTM.none_spec ep
      have hq := FixedWidthCounterTM.none_spec eq
      rw [same] at hp
      unfold value
      rw [Nat.add_assoc,hq,← Nat.succ_mul,Nat.succ_eq_add_one,hp,Nat.two_mul,Nat.pow_add]

end NPOracle.HistoryPairCounterTM
