import Theoretical.Machines.Core.StackDisjunctionTMModel
import Theoretical.Machines.SAT.SATReportTMModel
import Theoretical.Machines.SAT.SATClaimScanTMModel
import Theoretical.Machines.SAT.SATRefuteTMModel
import Theoretical.Hierarchy.Advice.AdaptiveSATShiftTMModel

namespace NPOracle.AdaptiveSATMatrixTM

open Turing SATQueryCertificate AdaptiveSATBlocks

noncomputable section

def front (G R : Generator) := StackDisjunctionTM.machine (SATReportTM.machine R) (SATClaimScanTM.machine G) rfl rfl
def machine (G R : Generator) := StackDisjunctionTM.machine (front G R) (SATRefuteTM.machine G) rfl rfl

abbrev Cfg (G R : Generator) := (machine G R).Cfg

def start (G R : Generator) (s : Layout) (word coins answers yes mask candidate : List Bool) : Cfg G R :=
  let a := SATReportTM.start R word coins answers s.coins s.calls s.copies
  let b := SATClaimScanTM.start G word coins answers yes s.copies s.coins s.calls s.witness
  let c := SATRefuteTM.start G word coins answers mask candidate s.coins s.calls
  let ab := StackDisjunctionTM.start (SATReportTM.machine R) (SATClaimScanTM.machine G) a b
  StackDisjunctionTM.start (front G R) (SATRefuteTM.machine G) ab c

abbrev answerTape (G R : Generator) : (machine G R).K := (machine G R).k₁

open Polynomial in
def matrixTime (G R : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  SATReportTM.reportTime R coins calls + SATClaimScanTM.scanTime G coins calls +
    SATRefuteTM.refuteTime G coins calls + C 4

/-- This interface describes the input to the controller after the shift
and two row selections. The response bits remain ordinary binary words. -/
def selectedStart (G R : Generator) (s : Layout) (word : List Bool)
    (first : Transcript s.firstSize) (second : Transcript s.secondSize) (third : Transcript s.thirdSize) : Cfg G R :=
  let (random, rest) := readPair (m := s.tapeSize) (n := s.shifts * s.slots + s.shifts * (s.slots * s.witness)) second
  let (traces, witnesses) := readPair (m := s.shifts * s.slots) (n := s.shifts * (s.slots * s.witness)) rest
  let (choice, tail) := readPair (m := s.shifts) (n := s.slots + s.witness) third
  let (mask, candidate) := readPair (m := s.slots) (n := s.witness) tail
  let j := (selected choice).getD ⟨0, Nat.zero_lt_succ _⟩
  start G R s word (AdaptiveSATShiftTM.packed s (readTapes s random * readShifts s first j))
    (List.ofFn (readTable traces j)) (List.ofFn (readTable witnesses j)) (List.ofFn mask) (List.ofFn candidate)

end

end NPOracle.AdaptiveSATMatrixTM
