import Theoretical.Machines.Core.FixedSuffixSelectTM
import Theoretical.Machines.SAT.RawSATBatchTimedReply
import Theoretical.Machines.BitOracle.BitOracleAppendInputHandoff

namespace NPOracle.FixedSuffixSelectTM

open Turing

private theorem select_replicate_append (keep : Bool) (selected tail mask : List Bool) :
    selectReversed (List.replicate selected.length keep ++ mask) (selected ++ tail) =
      (if keep then selected else []) ++ selectReversed mask tail := by
  induction selected with
  | nil => cases keep <;> rfl
  | cons bit selected ih =>
    cases keep <;> simp [List.length_cons, List.replicate_succ, selectReversed, ih]

/-- A fixed suffix mask extracts exactly one supplied tape or reply
block while retaining the whole leading input frame. -/
theorem select_middle_block (front discardedLeft kept discardedRight : List Bool) :
    selectSuffix
      (List.replicate discardedRight.length false ++ List.replicate kept.length true ++
        List.replicate discardedLeft.length false) (front ++ discardedLeft ++ kept ++ discardedRight) =
      front ++ kept := by
  simp only [selectSuffix, List.reverse_append]
  rw [List.append_assoc,
    ← List.length_reverse (as := discardedRight), select_replicate_append,
    ← List.length_reverse (as := kept), select_replicate_append,
    ← List.length_reverse (as := discardedLeft)]
  have tail := select_replicate_append false discardedLeft.reverse front.reverse []
  simp only [List.append_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append, selectReversed] at tail
  rw [tail]
  simp

private noncomputable def selectedProgram (mask : List Bool) (g : SATQueryCertificate.Generator) :=
  BitMachineCompose.polynomialComposition (transducer mask) (RawSATBatch.timedGenerator g)

/-- An actual timed query generator may select an arbitrary fixed mask of
tape and reply positions before running its original finite program. -/
noncomputable def selectGenerator (mask : List Bool) (g : SATQueryCertificate.Generator) :
    SATQueryCertificate.Generator where
  machine := (selectedProgram mask g).tm
  inputBool := rfl
  outputBool := g.outputBool
  generate := fun bits => g.generate (selectSuffix mask bits)
  clock := (selectedProgram mask g).time
  runs bits := by
    have runs := (selectedProgram mask g).outputsFun bits
    change TM2OutputsInTime (selectedProgram mask g).tm (bits.map id)
      (some ((g.generate (selectSuffix mask bits)).map (Equiv.cast g.outputBool).symm))
      ((selectedProgram mask g).time.eval bits.length) at runs
    let out := g.generate (selectSuffix mask bits)
    let time := (selectedProgram mask g).time.eval bits.length
    have mapped := BitOracleAppendInput.map_asTape g.outputBool out
    have finished : TM2OutputsInTime (selectedProgram mask g).tm (bits.map id)
        (some (BitOracleAppendInput.asTape g.outputBool out)) time := mapped ▸ runs
    have clean : TM2OutputsInTime (selectedProgram mask g).tm bits
        (some (BitOracleAppendInput.asTape g.outputBool out)) time := by
      have eq := congrArg (fun tape : List Bool => TM2OutputsInTime (selectedProgram mask g).tm tape
        (some (BitOracleAppendInput.asTape g.outputBool out)) time) (List.map_id bits)
      exact Eq.mp eq finished
    exact ⟨clean⟩

end NPOracle.FixedSuffixSelectTM
