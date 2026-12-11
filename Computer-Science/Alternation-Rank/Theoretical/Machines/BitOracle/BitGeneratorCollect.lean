import Theoretical.Machines.BitOracle.BitGeneratorRetain
import Theoretical.Machines.BitOracle.BitGeneratorSerial
import Theoretical.Machines.Core.FixedFramedPartTotal

namespace NPOracle.BitGeneratorCollect

open Turing ThresholdEncoding BitGeneratorSerial

/-- Each generator receives the same delimited word and tape. Its output
is appended to the physical suffix in order, leaving the input intact. -/
noncomputable def collectWith (width : Nat) (finish : SATQueryCertificate.Generator) :
    List SATQueryCertificate.Generator → SATQueryCertificate.Generator
  | [] => finish
  | g :: gs =>
    let take := FixedFramedPartTM.generator true width
    let current := BitGeneratorRetain.retain (compose take g)
    compose current (collectWith width finish gs)

theorem collect_with_values (word tape tail : List Bool) (gs : List SATQueryCertificate.Generator)
    (finish : SATQueryCertificate.Generator) :
    let base := unary word.length ++ word ++ tape
    (collectWith tape.length finish gs).generate (base ++ tail) =
      finish.generate (base ++ tail ++ gs.flatMap (fun g => g.generate base)) := by
  let base := unary word.length ++ word ++ tape
  change (collectWith tape.length finish gs).generate (base ++ tail) = _
  induction gs generalizing tail with
  | nil => simp only [collectWith, List.flatMap_nil, List.append_nil, base]
  | cons g gs ih =>
    change (collectWith tape.length finish gs).generate
      ((base ++ tail) ++ g.generate (FixedFramedPartTM.selected true tape.length (base ++ tail))) = _
    have kept : FixedFramedPartTM.selected true tape.length (base ++ tail) = base :=
      FixedFramedPartTM.selected_part true word tape tail
    rw [kept, List.append_assoc, ih]
    simp only [List.flatMap_cons, List.append_assoc, base]

noncomputable def collectResults (width : Nat) (gs : List SATQueryCertificate.Generator) :
    SATQueryCertificate.Generator :=
  collectWith width (FixedFramedPartTM.generator false width) gs

theorem collect_results_values (word tape : List Bool) (gs : List SATQueryCertificate.Generator) :
    let base := unary word.length ++ word ++ tape
    (collectResults tape.length gs).generate base = gs.flatMap (fun g => g.generate base) := by
  intro base
  have generated := collect_with_values word tape [] gs (FixedFramedPartTM.generator false tape.length)
  simp only [List.append_nil] at generated
  change _ = _ at generated
  exact generated.trans (FixedFramedPartTM.selected_part false word tape _)

end NPOracle.BitGeneratorCollect
