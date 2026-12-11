import Theoretical.Machines.Core.IndexedGeneratorStep
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.IndexedGenerator

open Turing StateTransition Polynomial SATQueryCertificate

noncomputable section

variable (G : Generator) (p : Polynomial Nat)

theorem schedule (w : List Bool) : Runs G p (initList (machine G p) w)
    (stage G p w.length (p.eval w.length) .start w [] [] [])
    ((UnaryScheduleTM.timeBound (plan p)).eval w.length) := by
  let S := schedulePhase G p
  let t : Tapes G := fun _ => []
  have inj : Function.Injective S.slot := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  have ran := StackPhaseLink.embed_run S inj (fun _ => rfl) t (UnaryScheduleTM.instructions (plan p))
    (instructions G p) (fun _ => rfl) (UnaryScheduleTM.run_schedule (plan p) w)
  have beginEq : StackPhaseLink.image S t (initList (UnaryScheduleTM.machine (plan p)) w) =
      initList (machine G p) w := by
    refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
    apply StackPhaseLink.place_agrees S inj
    · rintro (u|k)
      · cases u <;> rfl
      · rfl
    · rintro (k|(a|s)) out
      · rfl
      · rfl
      · exact False.elim (out ⟨s, rfl⟩)
  have endEq : StackPhaseLink.image S t (UnaryScheduleTM.final (plan p) w) =
      stage G p w.length (p.eval w.length) .start w [] [] [] := by
    refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
    apply StackPhaseLink.place_agrees S inj
    · exact fun _ => rfl
    · rintro (k|(a|s)) out
      · rfl
      · cases a <;> rfl
      · exact False.elim (out ⟨s, rfl⟩)
  rw [beginEq, endEq] at ran
  exact ran

private theorem map_cast {A : Type} (h : A = Bool) (w : List Bool) :
    w.map (cast h.symm) = cast (congrArg List h.symm) w := by
  cases h
  exact List.map_id w

private theorem inner (w : List Bool) :
    Nonempty (EvalsToInTime G.machine.step (input G w) (some (output G (G.generate w)))
      (G.clock.eval w.length)) := by
  rw [input, output, map_cast G.inputBool, map_cast G.outputBool]
  exact G.runs w

theorem output_length (w : List Bool) : (G.generate w).length ≤ G.queryClock.eval w.length := by
  have h := StackRunSize.length_after_run G.machine (inner G w) G.machine.k₁
  rw [output, BitMachineCompose.halt_at, List.length_map] at h
  have hi : ((input G w).stk G.machine.k₁).length ≤ w.length := by
    by_cases e : G.machine.k₁ = G.machine.k₀
    · have eq (k : G.machine.K) (h : k = G.machine.k₀) : ((input G w).stk k).length = w.length := by
        subst k
        rw [input, BitMachineCompose.init_at, List.length_map]
      exact (eq _ e).le
    · rw [input, BitMachineCompose.init_else _ _ e]
      exact Nat.zero_le _
  rw [Generator.queryClock, eval_add, eval_mul, eval_C, eval_X, Nat.mul_comm]
  exact h.trans (Nat.add_le_add_right hi _)

theorem invoke (n m : Nat) (w rev : List Bool) :
    Runs G p (working G p n m w rev (input G w)) (working G p n m w rev (output G (G.generate w)))
      (G.clock.eval w.length) := by
  let S := workPhase G p
  let t := bank G n m (fun _ => []) (true :: w) [] rev []
  have inj : Function.Injective S.slot := fun _ _ h => Sum.inl.inj h
  have eq (c : G.machine.Cfg) : StackPhaseLink.image S t c = working G p n m w rev c := by
    refine congrArg (TM2.Cfg.mk _ (.inl c.var : Reg G)) ?_
    apply StackPhaseLink.place_agrees S inj
    · exact fun _ => rfl
    · rintro (k|(a|s)) out
      · exact False.elim (out ⟨k, rfl⟩)
      · cases a <;> rfl
      · rfl
  have run := StackPhaseLink.embed_run S inj (fun _ => rfl) t G.machine.m (instructions G p)
    (fun _ => rfl) (inner G w)
  rw [eq, eq] at run
  exact run

/-- A subroutine may use the same input and output port. Its clean halt
configuration leaves the private bank empty once the output is drained. -/
theorem cycle (n m : Nat) (bits rev : List Bool) :
    Runs G p (stage G p n (m+1) .next bits [] rev [])
      (stage G p n m .next (true :: bits) [] ((G.generate bits).reverse ++ rev) [])
      (2 * bits.length + 4 + G.clock.eval bits.length + (G.generate bits).length) := by
  have cp := copy G p n m bits [] rev
  rw [List.append_nil] at cp
  have load := follow G p cp (restore G p n m [] bits.reverse rev)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at load
  have run := follow G p (follow G p (next_step G p n m bits rev) load) (invoke G p n m bits rev)
  have tail := drain G p n m bits rev (G.generate bits) (.inl G.machine.initialState)
  exact widen G p (follow G p run tail) (by omega)

end

end NPOracle.IndexedGenerator
