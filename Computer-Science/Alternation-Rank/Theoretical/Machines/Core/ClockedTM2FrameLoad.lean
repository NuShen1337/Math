import Theoretical.Machines.Core.ClockedTM2FrameTMModel
import Theoretical.Machines.Core.UnaryHornerTM

namespace NPOracle.ClockedTM2Budget.FrameTM

open Turing StateTransition
open UnaryProductTM (cells)

abbrev RunsIn (cs : List Nat) (depth : Nat) (x y : Cfg cs.length) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine cs depth).step x (some y) n)

theorem one {cs : List Nat} {depth : Nat} {x y : Cfg cs.length} (h : (machine cs depth).step x = some y) :
    RunsIn cs depth x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem follow {cs : List Nat} {depth : Nat} {x y z : Cfg cs.length} {p q : Nat}
    (a : RunsIn cs depth x y p) (b : RunsIn cs depth y z q) : RunsIn cs depth x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine cs depth).step p q _ _ _ a b⟩

theorem prepends_zeros {n : Nat} (count : Nat) (tail : Code n) (reg : Register) (words : Slot → List Bool) :
    TM2.stepAux (zeros count tail) reg words = TM2.stepAux tail reg
      (Function.update words (Sum.inl Front.output) (List.replicate count false ++ words (.inl .output))) := by
  induction count generalizing words with
  | zero => simp only [zeros, List.replicate_zero, List.nil_append, Function.update_eq_self]
  | succ count ih =>
    rw [zeros, TM2.stepAux, ih, Function.update_self, Function.update_idem]
    rw [List.replicate_add, List.append_assoc]
    rfl

variable (cs : List Nat) (depth : Nat)

private theorem seed_step (data : List Bool) : (machine cs depth).step (cfg (some .seed) {raw := data}) =
    some (cfg (some .read) {raw := data, output := List.replicate (4 * (depth + 10)) false}) := by
  change some (TM2.stepAux (zeros (4 * (depth + 10)) (jump .read)) (false, false) (slots {raw := data})) = _
  rw [prepends_zeros]
  apply congrArg some
  refine congrArg (TM2.Cfg.mk (some (Label.read : Label cs.length)) (false, false)) ?_
  funext k
  rcases k with (k | k)
  · cases k <;> simp [slots, cells]
  · rcases k with (k | k) <;> cases k <;> rfl

private theorem read_step (bit : Bool) (data stored : List Bool) (width pad : Nat) :
    (machine cs depth).step (cfg (some .read)
      {raw := bit :: data, stored := stored, width := width, output := List.replicate pad false}) =
    some (cfg (some .read)
      {raw := data, stored := bit :: stored, width := width + 1, output := List.replicate (pad + 4) false}) := by
  simp [machine, FinTM2.step, cfg, instructions, pop, slots, TM2.step, TM2.stepAux, jump, zeros]
  apply congrArg some
  refine congrArg (TM2.Cfg.mk (some (Label.read : Label cs.length)) (false, false)) ?_
  funext k
  rcases k with (k | (k | k)) <;> cases k <;> rfl

private theorem read_last (stored : List Bool) (width pad : Nat) :
    (machine cs depth).step (cfg (some .read) {stored := stored, width := width, output := List.replicate pad false}) =
    some (cfg (some (.eval (.enter 0 false))) {stored := stored, width := width, output := List.replicate pad false}) := by
  simp [machine, FinTM2.step, cfg, instructions, pop, slots, TM2.step, TM2.stepAux, jump]
  apply congrArg some
  congr 1
  funext k
  rcases k with (k | k)
  · cases k <;> rfl
  · rfl

private theorem read_run (data stored : List Bool) (width pad : Nat) :
    RunsIn cs depth (cfg (some .read) {raw := data, stored := stored, width := width, output := List.replicate pad false})
      (cfg (some (.eval (.enter 0 false)))
        {stored := data.reverse ++ stored, width := data.length + width, output := List.replicate (4 * data.length + pad) false})
      (data.length + 1) := by
  induction data generalizing stored width pad with
  | nil => simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add] using
      (one (read_last cs depth stored width pad))
  | cons bit data ih =>
    have h := follow (one (read_step cs depth bit data stored width pad)) (ih (bit :: stored) (width + 1) (pad + 4))
    have w : data.length + (width + 1) = (bit :: data).length + width := by simp; omega
    have z : 4 * data.length + (pad + 4) = 4 * (bit :: data).length + pad := by simp; omega
    rw [w, z, Nat.add_comm 1 (data.length + 1)] at h
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] using h

theorem load_run (data : List Bool) : RunsIn cs depth (cfg (some .seed) {raw := data})
    (cfg (some (.eval (.enter 0 false)))
      {stored := data.reverse, width := data.length, output := List.replicate (4 * (data.length + depth + 10)) false}) (data.length + 2) := by
  have h := follow (one (seed_step cs depth data)) (read_run cs depth data [] 0 (4 * (depth + 10)))
  rw [show 4 * data.length + 4 * (depth + 10) = 4 * (data.length + depth + 10) by omega,
    show 1 + (data.length + 1) = data.length + 2 by omega] at h
  simpa only [List.append_nil, Nat.add_zero] using h

private theorem horner_image (l : Option (UnaryHornerTM.Label cs.length)) (t : Tapes) (flag : Bool) (value : Nat) :
    StackPhaseLink.image (polyPhase cs.length) (slots t) (UnaryHornerTM.config l flag t.width value 0) =
      cfg (some (l.elim .padding .eval)) (setActive (setActive t (!flag) 0) flag value) := by
  refine congrArg (TM2.Cfg.mk _ (false, false)) ?_
  apply StackPhaseLink.place_agrees _ (fun _ _ h => Sum.inr.inj h)
  · intro k
    cases flag <;> rcases k with (k | k) <;> cases k <;> rfl
  · intro k other
    rcases k with (k | k)
    · cases flag <;> cases k <;> rfl
    · exact False.elim (other ⟨k, rfl⟩)

theorem evaluate_run (p : Polynomial Nat) (stored out : List Bool) (width : Nat) :
    let cs := UnaryHornerTM.coefficientsOf p
    let t : Tapes := {stored := stored, width := width, output := out}
    RunsIn cs depth (cfg (some (.eval (.enter 0 false))) t)
      (cfg (some .padding) (setActive t (UnaryHornerTM.finalSlot cs.length false) (p.eval width)))
      ((UnaryHornerTM.clockPolynomial cs 0).eval width) := by
  let coeff := UnaryHornerTM.coefficientsOf p
  let t : Tapes := {stored := stored, width := width, output := out}
  have run := StackPhaseLink.embed_run (polyPhase coeff.length) (fun _ _ h => Sum.inr.inj h) (fun _ => rfl)
    (slots t) (UnaryHornerTM.instructions coeff) (instructions coeff depth) (fun _ => rfl) (UnaryHornerTM.run_polynomial p width)
  rw [horner_image, horner_image] at run
  have start : setActive (setActive t (!false) 0) false 0 = t := rfl
  rw [start] at run
  have blank (b : Bool) : setActive t (!b) 0 = t := by cases b <;> rfl
  rw [blank] at run
  exact run

end NPOracle.ClockedTM2Budget.FrameTM
