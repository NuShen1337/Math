import Theoretical.Hierarchy.Toda.TodaFourPorts
import Theoretical.Hierarchy.Toda.TodaPortWriter
import Theoretical.Hierarchy.Toda.TodaFiniteControl
import Theoretical.Machines.SAT.RawSATBatchTimedReply

namespace NPOracle.TodaExistential.Timed.Ports

open Turing StateTransition Polynomial RawSATBatch

section
open BitMachineCompose

variable {A B : FinTM2} {out : A.Γ A.k₁ ≃ Bool} {inp : B.Γ B.k₀ ≃ Bool}

/-- Only the output port of the second machine is prescribed. Work
stacks may be nonempty when its program stops. -/
theorem sequence_run (data : List (A.Γ A.k₀)) (mid : List Bool) (p q : Nat)
    (first : TM2OutputsInTime A data (some (mid.map out.symm)) p)
    {d : B.Cfg} (second : Nonempty (EvalsToInTime B.step (initList B (mid.map inp.symm)) (some d) q))
    (halt : d.l = none) :
    ∃ e : (BitMachineCompose.machine A B out inp).Cfg,
      RunsIn out inp (initList (BitMachineCompose.machine A B out inp) data) e (p + q + 2 * mid.length + 4) ∧
      e.l = none ∧ e.stk (.inr (some B.k₁)) = d.stk B.k₁ := by
  have a := StackPhaseLink.embed_run (firstPhase A B) (fun _ _ h => Sum.inl.inj h) (fun _ => rfl)
    (fun _ => []) A.m (BitMachineCompose.instructions A B out inp) (fun _ => rfl) ⟨first⟩
  rw [first_start (out := out) (inp := inp)] at a
  have b := StackPhaseLink.embed_run (secondPhase A B) (fun _ _ h => Option.some.inj (Sum.inr.inj h)) (fun _ => rfl)
    (fun _ => []) B.m (BitMachineCompose.instructions A B out inp) (fun _ => rfl) second
  let image := StackPhaseLink.image (secondPhase A B) (fun _ => []) d
  let final : BitMachineCompose.Cfg A B := ⟨none,.inl A.initialState,image.stk⟩
  have last : (BitMachineCompose.machine A B out inp).step image = some final := by
    unfold final image StackPhaseLink.image
    rw [halt]
    rfl
  have run := BitMachineCompose.follow (BitMachineCompose.follow (BitMachineCompose.follow
    (BitMachineCompose.follow a (BitMachineCompose.one (bridge_start (out := out) (inp := inp) _)))
      (run_bridge (out := out) (inp := inp) mid)) b) (BitMachineCompose.one last)
  rw [show p + 1 + 2 * (mid.length + 1) + q + 1 = p + q + 2 * mid.length + 4 by omega] at run
  refine ⟨final,run,rfl,?_⟩
  exact StackPhaseLink.place_here (secondPhase A B)
    (fun _ _ e => Option.some.inj (Sum.inr.inj e)) (fun _ => []) d.stk B.k₁

end

private def polarity (accept : Bool) : Bool ≃ Bool where
  toFun b := b == accept
  invFun b := b == accept
  left_inv b := by cases b <;> cases accept <;> rfl
  right_inv b := by cases b <;> cases accept <;> rfl

noncomputable def clockBound (p q r clock gen : Polynomial Nat) :=
  let total := X + (p + (q + r))
  gen.comp (X + 1 + total) + (total + 4 + clock + 1) + 2 * (2 * total + 4) + 4

theorem compile (V : ThreeBlockTime.Verifier) (accept : Bool) (p q r clock : Polynomial Nat) :
    ∃ (W : Verifier) (time : Polynomial Nat), ∀ (w a b c : List Bool) (bit : Bool)
      {n : Nat} (x : Transcript n), a.length = p.eval w.length → b.length = q.eval w.length →
      c.length = r.eval w.length → List.ofFn x = a ++ (b ++ c) → V.runs clock w a b c bit →
      W.Runs (time.eval w.length) (fixedInput w) x (bit == accept) := by
  obtain ⟨G,hG⟩ := generator p q
  let A := timedGenerator G
  let B := machine V
  let inp : B.Γ B.k₀ ≃ Bool := Equiv.refl Bool
  let M := BitMachineCompose.machine A.tm B A.outputAlphabet inp
  let out : M.Γ M.k₁ ≃ Bool := (Equiv.cast V.output).trans (polarity accept)
  refine ⟨FiniteControl.restrict M A.inputAlphabet out,clockBound p q r clock G.clock,?_⟩
  intro w a b c bit n x ha hb hc hx run
  have first : TM2OutputsInTime A.tm ((raw w a b c).map A.inputAlphabet.symm)
      (some ((pack w a b c).map A.outputAlphabet.symm)) (G.clock.eval (raw w a b c).length) := by
    rw [← hG w a b c ha hb]
    exact A.outputsFun _
  obtain ⟨d,h,halt,res⟩ := simulate V run
  have second : Nonempty (EvalsToInTime B.step (initList B ((pack w a b c).map inp.symm))
      (some d) (w.length + a.length + b.length + c.length + 4 + clock.eval w.length + 1)) := by
    have e : (pack w a b c).map inp.symm = pack w a b c := List.map_id _
    rw [e]
    exact h
  obtain ⟨e,⟨steps⟩,done,answer⟩ := sequence_run (out := A.outputAlphabet) (inp := inp)
    _ (pack w a b c) _ _ first second halt
  refine FiniteControl.simulate M A.inputAlphabet out _ _ _ e ?_ done ?_
  · rw [hx]
    have time : (clockBound p q r clock G.clock).eval w.length =
        G.clock.eval (raw w a b c).length +
        (w.length + a.length + b.length + c.length + 4 + clock.eval w.length + 1) +
        2 * (pack w a b c).length + 4 := by
      simp only [clockBound,eval_add,eval_comp,eval_mul,eval_X,eval_one,eval_ofNat,raw,fixedInput,
        List.length_append,ThresholdEncoding.unary_length,pack,packet_length,ha,hb,hc]
      simp only [Nat.add_assoc]
      omega
    rw [time]
    exact steps
  · refine answer.trans (res.trans ?_)
    cases bit <;> cases accept <;> rfl

end NPOracle.TodaExistential.Timed.Ports
