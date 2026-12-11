import Theoretical.Machines.Core.IteratedGeneratorStep
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.IteratedGenerator

open Turing StateTransition Polynomial SATQueryCertificate
open IndexedGenerator (input output)

noncomputable section

variable (G : Generator)

private theorem map_cast {A : Type} (h : A = Bool) (w : List Bool) :
    w.map (cast h.symm) = cast (congrArg List h.symm) w := by
  cases h
  exact List.map_id w

private theorem inner (w : List Bool) :
    Nonempty (EvalsToInTime G.machine.step (input G w) (some (output G (G.generate w)))
      (G.clock.eval w.length)) := by
  rw [input, output, map_cast G.inputBool, map_cast G.outputBool]
  exact G.runs w

theorem invoke (m : Nat) (w : List Bool) :
    Runs G (working G m (input G w)) (working G m (output G (G.generate w)))
      (G.clock.eval w.length) := by
  let S := workPhase G
  let t := bank G m (fun _ => []) [] [] []
  have inj : Function.Injective S.slot := fun _ _ h => Sum.inl.inj h
  have eq (c : G.machine.Cfg) : StackPhaseLink.image S t c = working G m c := by
    refine congrArg (TM2.Cfg.mk _ (.inl c.var : Reg G)) ?_
    apply StackPhaseLink.place_agrees S inj
    · exact fun _ => rfl
    · rintro (k|a) out
      · exact False.elim (out ⟨k, rfl⟩)
      · cases a <;> rfl
  have run := StackPhaseLink.embed_run S inj (fun _ => rfl) t G.machine.m (instructions G)
    (fun _ => rfl) (inner G w)
  rw [eq, eq] at run
  exact run

variable (bounded : ∀ w, (G.generate w).length ≤ w.length)

include bounded in
theorem cycle (m n : Nat) (w : List Bool) (hw : w.length ≤ n) :
    Runs G (stage G (m + 1) .next [] w.reverse [])
      (stage G m .next [] (G.generate w).reverse []) ((perCall G).eval n) := by
  have load := restore G m [] w.reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at load
  have step := follow G (follow G (next_step G m w.reverse) load) (invoke G m w)
  have tail := drain G m [] (G.generate w) (.inl G.machine.initialState)
  rw [List.append_nil] at tail
  refine widen G (follow G step tail) ?_
  have ht : G.clock.eval w.length ≤ G.clock.eval n := RawSATBatch.nat_polynomial_eval_monotone G.clock hw
  have hl := bounded w
  simp only [perCall, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

include bounded in
theorem rounds (m n : Nat) (w : List Bool) (hw : w.length ≤ n) :
    Runs G (stage G m .next [] w.reverse [])
      (stage G 0 .next [] (G.generate^[m] w).reverse []) (m * (perCall G).eval n) ∧
    (G.generate^[m] w).length ≤ n := by
  induction m generalizing w with
  | zero => exact ⟨by rw [Nat.zero_mul]; exact ⟨⟨⟨0,rfl⟩, le_rfl⟩⟩, hw⟩
  | succ m ih =>
    obtain ⟨rest,len⟩ := ih (G.generate w) ((bounded w).trans hw)
    rw [Function.iterate_succ_apply, Nat.succ_mul, Nat.add_comm (m * _)]
    exact ⟨follow G (cycle G bounded m n w hw) rest, len⟩

theorem split_length (w : List Bool) : (split w).1 + (split w).2.length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => cases b <;> simp only [split,List.length_cons] <;> omega

theorem split_unary (i : Nat) (w : List Bool) : split (ThresholdEncoding.unary i ++ w) = (i, w) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ThresholdEncoding.unary, List.replicate_succ, List.cons_append, List.cons_append, split]
    unfold ThresholdEncoding.unary at ih
    rw [ih]

theorem start_eq (w : List Bool) : initList (machine G) w = stage G 0 .count w [] [] := by
  refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
  funext k
  rcases k with k | a
  · exact BitMachineCompose.init_else (machine G) w (k := .inl k) Sum.inl_ne_inr
  · cases a <;> rfl

theorem halt_eq (w : List Bool) : haltList (machine G) w = last G w := by
  refine congrArg (TM2.Cfg.mk _ (.inr none : Reg G)) ?_
  funext k
  rcases k with k | a
  · exact BitMachineCompose.halt_else (machine G) w (k := .inl k) Sum.inl_ne_inr
  · cases a <;> rfl

include bounded in
theorem run (w : List Bool) : Nonempty (TM2OutputsInTime (machine G) w
    (some (G.generate^[(split w).1] (split w).2)) ((clock G).eval w.length)) := by
  have len := split_length w
  have head := strip G 0 w
  rw [Nat.zero_add] at head
  have setup := reverse G (split w).1 (split w).2 []
  rw [List.append_nil] at setup
  obtain ⟨body,bound⟩ := rounds G bounded (split w).1 w.length (split w).2 (by omega)
  let result := G.generate^[(split w).1] (split w).2
  have tail := follow G (done_step G result.reverse) (finish G result.reverse [])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at tail
  change Runs G (initList (machine G) w) (haltList (machine G) result) _
  rw [start_eq, halt_eq]
  refine widen G (follow G (follow G (follow G head setup) body) tail) ?_
  have paid := Nat.mul_le_mul_right ((perCall G).eval w.length)
    (show (split w).1 ≤ w.length by omega)
  simp only [clock, eval_add, eval_mul, eval_ofNat, eval_X, result]
  omega

def repeatCalls (bounded : ∀ w, (G.generate w).length ≤ w.length) : Generator where
  machine := machine G
  inputBool := rfl
  outputBool := rfl
  generate w := G.generate^[(split w).1] (split w).2
  clock := clock G
  runs := run G bounded

end

end NPOracle.IteratedGenerator
