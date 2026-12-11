import Theoretical.Hierarchy.Advice.PrefixFinderModel
import Theoretical.Hierarchy.Advice.PrefixLoop
import Theoretical.Hierarchy.Toda.TodaUniform
import Theoretical.Machines.BitOracle.BitOraclePrecomposeTrace

namespace NPOracle.PrefixSearch.Loop

open Turing BitOracleTime BitOracleReplay BitQuerySubstitution
  RawSATBatch ThresholdEncoding Polynomial BitEmit
open BitOracleRepeat (slots growth)
open BitOracleSequence (Clean)
open SATQueryCertificate (Generator)

noncomputable section

variable (P : Tester) (R : Task)

abbrev Inputs := Σ w : List Bool, Transcript (P.coins.eval (R.size w))

def original (a : Inputs P R) := beforeInput a.1 a.2

def formatted (a : Inputs P R) := input P R a.1 a.2

theorem prepare_writer : Writes (original P R) (formatted P R) := by
  let s := original P R
  have framed : Writes s (fun a => SATQueryCertificate.frame a.1 (List.ofFn a.2)) := Writes.input s
  obtain ⟨hw,ht⟩ := TodaExistential.Timed.read_frame (w := fun a : Inputs P R => a.1)
    (r := fun a => List.ofFn a.2) framed
  have n := hw.length
  have width : Counts s (fun a => R.width a.1) := (n.eval R.witness).add (Counts.constant s 1)
  have size : Counts s (fun a => R.size a.1) :=
    ((n.add (Counts.constant s 1)).add n).add width
  have hdr : Writes s (fun a => header R a.1) := (size.unary.append n.unary).append hw
  exact ((width.unary.append hdr.length.unary).append hdr).append ht

def reqSize : Polynomial Nat := X + 1 + X + (R.witness + 1)

def frontSize : Polynomial Nat := reqSize R + 1 + (X + 1) + X

def loopTime : Polynomial Nat :=
  let f := frontSize R
  let n := R.witness + 1
  let c := P.randomBits R
  let t := P.time.comp (reqSize R)
  let body := C 2 * (f+n+c) + C 9 + t +
    (C (slots P.machine).length * (f+n+c + t * C (growth P.machine) + 1) + 1)
  n + C 2 * f + C 3 + n * body + (c + 1 + (C 2 * n + f + C 4))

theorem req_eval (w : List Bool) : (reqSize R).eval w.length = R.size w := by
  simp only [reqSize,eval_add,eval_X,eval_one,Task.size,Task.width]

theorem header_eval (w : List Bool) : (frontSize R).eval w.length = (header R w).length := by
  simp only [frontSize,eval_add,eval_X,eval_one,req_eval,header,List.length_append,unary_length]

theorem coin_eval (w : List Bool) :
    (P.randomBits R).eval w.length = P.coins.eval (R.size w) := by
  change (P.coins.comp (reqSize R)).eval _ = _
  rw [eval_comp,req_eval]

theorem clock_eq (w : List Bool) : (loopTime P R).eval w.length = time P R w := by
  simp only [loopTime,eval_add,eval_mul,eval_comp,eval_C,eval_one,req_eval,header_eval,coin_eval,
    time,passTime,totalTime,Task.width]

def joined (g : Generator) (M : Machine) :=
  let A := timedGenerator g
  BitOraclePrecompose.machine A.tm A.inputAlphabet A.outputAlphabet M

theorem join (g : Generator) (M : Machine) (x y z : List Bool) (p : Nat)
    (first : g.generate x = y) (second : Clean M answerBit y z p) :
    Clean (joined g M) answerBit x z (g.clock.eval x.length + p + 2 * y.length + 4) := by
  let A := timedGenerator g
  let c := haltList M.base (z.map M.outputAlphabet.symm)
  have halt : c.l = none := rfl
  obtain ⟨log,trace⟩ := TraceWithin.of_run M.queryAt second
  have front : TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm)
      (some (y.map A.outputAlphabet.symm)) (g.clock.eval x.length) := by
    rw [← first]
    exact A.outputsFun x
  have full := BitOraclePrecompose.precompose_trace (A := A.tm) (B := M) (oracle := answerBit)
    (input := A.inputAlphabet) (output := A.outputAlphabet) _ y c halt _ _ log front trace
  have final : BitOraclePrecompose.finished A.tm M c =
      haltList (joined g M).base (z.map M.outputAlphabet.symm) := by
    refine congrArg (TM2.Cfg.mk _ _) ?_
    apply StackPhaseLink.place_agrees _ (fun _ _ e => Option.some.inj (Sum.inr.inj e))
    · intro k
      by_cases e : k = M.base.k₁
      · subst k
        exact (BitMachineCompose.halt_at (joined g M).base (z.map M.outputAlphabet.symm)).trans
          (BitMachineCompose.halt_at M.base (z.map M.outputAlphabet.symm)).symm
      · have ne : Sum.inr (some k) ≠ (joined g M).base.k₁ :=
          fun h => e (Option.some.inj (Sum.inr.inj h))
        exact (BitMachineCompose.halt_else (joined g M).base (z.map M.outputAlphabet.symm) ne).trans
          (BitMachineCompose.halt_else M.base (z.map M.outputAlphabet.symm) e).symm
    · rintro (k|(_|k)) outside
      · rfl
      · rfl
      · exact False.elim (outside ⟨k,rfl⟩)
  rw [final] at full
  exact full.to_run

def originalSize : Polynomial Nat := X + 1 + X + P.randomBits R

def packetSize : Polynomial Nat :=
  R.witness + 1 + 1 + (frontSize R + 1) + frontSize R + P.randomBits R

def combined (g : Generator) : Polynomial Nat :=
  g.clock.comp (originalSize P R) + loopTime P R + C 2 * packetSize P R + C 4

theorem combined_eq (g : Generator) (a : Inputs P R) :
    (combined P R g).eval a.1.length = g.clock.eval (original P R a).length + time P R a.1 +
      2 * (formatted P R a).length + 4 := by
  simp only [combined,packetSize,originalSize,eval_add,eval_mul,eval_comp,eval_C,eval_one,eval_X,
    header_eval,coin_eval,clock_eq,original,beforeInput,SATQueryCertificate.frame,List.length_append,
    unary_length,List.length_ofFn,formatted,input,packet,Task.width]

end

end NPOracle.PrefixSearch.Loop
