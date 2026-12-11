import Theoretical.Machines.Core.IndexedGeneratorCall
import Theoretical.Machines.BitOracle.BitMachineClean

namespace NPOracle.IndexedGenerator

open Turing StateTransition Polynomial SATQueryCertificate ThresholdEncoding

noncomputable section

variable (G : Generator) (p : Polynomial Nat)

private theorem charge (w : List Bool) (i : Nat) (hi : i < p.eval w.length) :
    let bits := unary i ++ w
    2 * bits.length + 4 + G.clock.eval bits.length + (G.generate bits).length +
        (G.generate bits).length ≤ (perCall G p).eval w.length := by
  let bits := unary i ++ w
  have h : bits.length ≤ (width p).eval w.length := by
    simp only [bits, width, List.length_append, unary_length, eval_add, eval_one, eval_X]
    omega
  have ht := RawSATBatch.nat_polynomial_eval_monotone G.clock h
  have hl := (output_length G bits).trans (RawSATBatch.nat_polynomial_eval_monotone G.queryClock h)
  simp only [perCall, eval_add, eval_mul, eval_ofNat, eval_comp]
  change G.clock.eval bits.length ≤ G.clock.eval ((width p).eval w.length) at ht
  change (G.generate bits).length ≤ G.queryClock.eval ((width p).eval w.length) at hl
  unfold bits at *
  omega

private theorem chunks_succ (w : List Bool) (i : Nat) :
    chunks G w (i + 1) = chunks G w i ++ G.generate (unary i ++ w) := by
  simp [chunks, List.range_succ]

/-- Reserve a step for each collected bit. At the end this pays for
reversing the concatenation into the output stack. -/
private theorem rounds (w : List Bool) (k : Nat) (hk : k ≤ p.eval w.length) :
    ∃ t, Runs G p (stage G p w.length (p.eval w.length) .next (false :: w) [] [] [])
        (stage G p w.length (p.eval w.length - k) .next (unary k ++ w) [] (chunks G w k).reverse []) t ∧
      t + (chunks G w k).length ≤ k * (perCall G p).eval w.length := by
  induction k with
  | zero =>
    simp only [chunks, List.range_zero, List.flatMap_nil, List.reverse_nil, List.length_nil, Nat.zero_mul]
    exact ⟨0, ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩, le_rfl⟩
  | succ k ih =>
    obtain ⟨t, run, cost⟩ := ih (Nat.le_of_succ_le hk)
    have ht := charge G p w k hk
    have next := cycle G p w.length (p.eval w.length - (k + 1)) (unary k ++ w) (chunks G w k).reverse
    rw [show p.eval w.length - k = p.eval w.length - (k+1) + 1 by omega] at run
    rw [chunks_succ, List.reverse_append, List.length_append, Nat.succ_mul]
    refine ⟨_, follow G p run next, ?_⟩
    dsimp only at ht
    omega

theorem run (w : List Bool) :
    Runs G p (initList (machine G p) w)
      (last G p w.length (unary (p.eval w.length) ++ w) (chunks G w (p.eval w.length)))
      ((time G p).eval w.length) := by
  obtain ⟨t, body, cost⟩ := rounds G p w (p.eval w.length) le_rfl
  rw [Nat.sub_self] at body
  have setup := follow G p (schedule G p w) (start_step G p w.length _ w)
  have calls := follow G p setup body
  let src := unary (p.eval w.length) ++ w
  let result := chunks G w (p.eval w.length)
  have tail := follow G p (done_step G p w.length src result.reverse) (finish G p w.length src result.reverse [])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at tail
  refine widen G p (follow G p calls tail) ?_
  simp only [time, eval_add, eval_one, eval_mul, eval_ofNat, result]
  omega

theorem clean_run (w : List Bool) :
    Nonempty (TM2OutputsInTime (clean G p) w (some (chunks G w (p.eval w.length)))
      ((clock G p).eval w.length)) := by
  have h := BitMachineClean.clean_clock (machine G p) w _ _ (run G p w) rfl
  rw [clock, BitMachineClean.clock]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_one, eval_ofNat]
  exact h

def tabulate : Generator where
  machine := clean G p
  inputBool := rfl
  outputBool := rfl
  generate w := chunks G w (p.eval w.length)
  clock := clock G p
  runs := clean_run G p

theorem emits : Emits G p := ⟨tabulate G p, fun _ => rfl⟩

end

end NPOracle.IndexedGenerator
