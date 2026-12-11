import Theoretical.Hierarchy.Advice.AdaptiveSATMatrixTMModel
import Theoretical.Machines.Core.StackDisjunctionTM
import Theoretical.Machines.SAT.SATReportTM
import Theoretical.Machines.SAT.SATRefuteTM

namespace NPOracle.AdaptiveSATMatrixTM

open Turing StateTransition SATQueryCertificate AdaptiveSATBlocks

noncomputable section

private def result (s : Layout) (query : Query s) (out : Output s) (tapes : Tapes s)
    (trace : Transcript s.slots) (yes : Transcript (s.slots * s.witness))
    (mask : Transcript s.slots) (candidate : Transcript s.witness) : Bool :=
  report s out tapes trace ||
    !(List.finRange s.slots).all (fun i => !(trace i) || verify s query tapes i (history trace i) (readTable yes i)) ||
    match selected mask with
    | none => false
    | some i => !(trace i) && verify s query tapes i (history trace i) candidate

private theorem run_fields (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (tapes : Tapes s) (trace : Transcript s.slots) (yes : Transcript (s.slots * s.witness))
      (mask : Transcript s.slots) (candidate : Transcript s.witness),
    StackDisjunctionTM.Computes (machine G R) rfl
      (start G R s word (AdaptiveSATShiftTM.packed s tapes) (List.ofFn trace) (List.ofFn yes)
        (List.ofFn mask) (List.ofFn candidate))
      (result s (uniformQuery G coins calls word) out tapes trace yes mask candidate)
      ((matrixTime G R coins calls).eval word.length) := by
  dsimp only
  intro out output tapes trace yes mask candidate
  let s := uniformLayout G coins calls word.length
  let query := uniformQuery G coins calls word
  let random := AdaptiveSATShiftTM.packed s tapes
  let bits := List.ofFn trace
  let a := SATReportTM.start R word random bits s.coins s.calls s.copies
  let b := SATClaimScanTM.start G word random bits (List.ofFn yes) s.copies s.coins s.calls s.witness
  let c := SATRefuteTM.start G word random bits (List.ofFn mask) (List.ofFn candidate) s.coins s.calls
  let x := report s out tapes trace
  let y := !(List.finRange s.slots).all (fun i => !(trace i) || verify s query tapes i (history trace i) (readTable yes i))
  let z := match selected mask with
    | none => false
    | some i => !(trace i) && verify s query tapes i (history trace i) candidate
  let p := (SATReportTM.reportTime R coins calls).eval word.length
  let q := (SATClaimScanTM.scanTime G coins calls).eval word.length
  let r := (SATRefuteTM.refuteTime G coins calls).eval word.length
  have runA : StackDisjunctionTM.Computes (SATReportTM.machine R) rfl a x p :=
    SATReportTM.run_report G R coins calls word out output tapes trace
  have runB : StackDisjunctionTM.Computes (SATClaimScanTM.machine G) rfl b y q :=
    ⟨SATClaimScanTM.final G word s.coins s.calls s.witness y,
      SATClaimScanTM.run_scan G coins calls word tapes trace yes, rfl, rfl⟩
  have runC : StackDisjunctionTM.Computes (SATRefuteTM.machine G) rfl c z r := by
    obtain ⟨u, run, halt, bit⟩ := SATRefuteTM.run_refutation G coins calls word tapes trace mask candidate
    refine ⟨u, run, halt, ?_⟩
    unfold z
    cases h : selected mask <;> rw [h] at bit <;> exact bit
  let ab := StackDisjunctionTM.start (SATReportTM.machine R) (SATClaimScanTM.machine G) a b
  have runAB : StackDisjunctionTM.Computes (front G R) rfl ab (x || y) (p + q + 2) :=
    StackDisjunctionTM.run_or (SATReportTM.machine R) (SATClaimScanTM.machine G) rfl rfl a b x y p q
      rfl rfl rfl rfl runA runB
  have full := StackDisjunctionTM.run_or (front G R) (SATRefuteTM.machine G) rfl rfl ab c (x || y) z
    (p + q + 2) r rfl rfl rfl rfl runAB runC
  have clock : p + q + 2 + r + 2 = (matrixTime G R coins calls).eval word.length := by
    simp only [p, q, r, matrixTime, Polynomial.eval_C, Polynomial.eval_add]
    omega
  rw [clock] at full
  have resultEq : result s query out tapes trace yes mask candidate = (x || y || z) := by
    unfold result z
    cases selected mask <;> rfl
  rw [resultEq]
  exact full

/-- Once the shift and two selected rows are on the input stacks, this
finite controller executes all three tests and returns the exact Boolean
matrix of the alternating-block theorem. -/
theorem run_selected_matrix (G R : Generator) (coins calls : Polynomial Nat) (word : List Bool) :
    let s := uniformLayout G coins calls word.length
    ∀ (out : Output s),
    (∀ tape a, R.generate (frame (frame word (tapeWord tape)) (List.ofFn a)) = [out tape a]) →
    ∀ (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize),
    ∃ c : Cfg G R, Nonempty (EvalsToInTime (machine G R).step (selectedStart G R s word first second third)
      (some c) ((matrixTime G R coins calls).eval word.length)) ∧ c.l = none ∧
      c.stk (answerTape G R) = [check s (uniformQuery G coins calls word) out first second third] := by
  dsimp only
  intro out output first second third
  let s := uniformLayout G coins calls word.length
  let randomRest := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
  let tables := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) randomRest.2
  let choice := readPair (m := s.shifts) (n := s.slots + s.witness) third
  let response := readPair (m := s.slots) (n := s.witness) choice.2
  let j := (selected choice.1).getD ⟨0, Nat.zero_lt_succ _⟩
  let shifted := readTapes s randomRest.1 * readShifts s first j
  let trace := readTable tables.1 j
  let yes := readTable tables.2 j
  let query := uniformQuery G coins calls word
  have eq : check s query out first second third = result s query out shifted trace yes response.1 response.2 := by
    change (report s out shifted trace ||
      !(List.finRange s.slots).all (fun i => !(trace i) || verify s query shifted i (history trace i) (readTable yes i)) ||
      match (selected response.1).map (fun i => (i,response.2)) with
      | none => false
      | some (i,w) => !(trace i) && verify s query shifted i (history trace i) w) = _
    unfold result
    cases selected response.1 <;> rfl
  obtain ⟨c,run,halt,bit⟩ := run_fields G R coins calls word out output shifted trace yes response.1 response.2
  refine ⟨c,run,halt,?_⟩
  exact bit.trans (congrArg (fun b => [b]) eq.symm)

end

end NPOracle.AdaptiveSATMatrixTM
