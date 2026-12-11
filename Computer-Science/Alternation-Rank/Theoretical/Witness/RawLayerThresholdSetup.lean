import Theoretical.Witness.RawLayerThresholdTMModel
import Theoretical.Witness.LayerThresholdInputRun
import Theoretical.Machines.Core.ClockedLayerMarkTM

namespace NPOracle.OracleDiagonal.RawLayerThresholdTM

open Turing NondeterministicTime StackPhaseLink
open ClockedTM2Budget.Machine (UniformRun)

def blank : Slot → List Bool := fun _ => []

noncomputable def inputImage (c : LayerThresholdInputTM.Cfg) : Cfg := image inputPhase blank c

noncomputable def markImage (c : ClockedLayerMarkTM.Cfg) : Cfg := image markPhase blank c

noncomputable def finishImage (c : ClockedLayerMarkTM.Cfg) : Cfg :=
  ⟨none, .inr c.var, (markImage c).stk⟩

private theorem inputSlot_injective : Function.Injective inputPhase.slot := fun _ _ h => Sum.inl.inj h

theorem markSlot_injective : Function.Injective markPhase.slot := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

theorem initial (raw : List Bool) : inputImage (initList LayerThresholdInputTM.machine raw) = initList machine raw := by
  refine congrArg (TM2.Cfg.mk (some (.input .tag : Label)) (.inl {} : Register)) ?_
  apply place_agrees inputPhase inputSlot_injective
  · intro k
    cases k <;> rfl
  · intro k other
    rcases k with (k | ⟨⟩)
    · exact False.elim (other ⟨k, rfl⟩)
    · rfl

theorem input_step (O : Oracle) (b : Bool) {a c : LayerThresholdInputTM.Cfg}
    (move : LayerThresholdInputTM.machine.step a = some c) : step O b (inputImage a) = some (inputImage c) := by
  obtain ⟨l, r, t⟩ := a
  cases l with
  | none => cases move
  | some l =>
    change TM2.step (instructions b) (inputImage ⟨some l, r, t⟩) = _
    exact embed_step inputPhase inputSlot_injective (fun _ => rfl) blank
      LayerThresholdInputTM.instructions (instructions b) (fun _ => rfl) move

theorem embed_input (O : Oracle) {a c : LayerThresholdInputTM.Cfg} {n : Nat}
    (run : LayerThresholdInputTM.Segment a n c) : UniformRun (step O) (inputImage a) n (inputImage c) := by
  induction run with
  | refl => exact .refl _
  | step move _ ih => exact .step (fun b => input_step O b (move b)) ih

def earlyFinish (c : LayerThresholdInputTM.Cfg) (value : Bool) : Cfg :=
  ⟨none, .inr (some value), fun k => match k with | .inl l => c.stk l | .inr () => []⟩

theorem input_reply (O : Oracle) (b : Bool) (c : LayerThresholdInputTM.Cfg) (value : Bool)
    (stops : c.l = none) (answer : c.var.result = some value) :
    step O b (inputImage c) = some (earlyFinish c value) := by
  have words : place inputPhase blank c.stk = (earlyFinish c value).stk := by
    apply place_agrees inputPhase inputSlot_injective
    · intro k; rfl
    · intro k outside
      rcases k with (k | ⟨⟩)
      · exact False.elim (outside ⟨k, rfl⟩)
      · rfl
  simp [inputImage, image, step, stops, inputPhase, instructions, TM2.step, TM2.stepAux, earlyResult, answer]
  exact congrArg (TM2.Cfg.mk (none : Option Label) (.inr (some value) : Register)) words

theorem ready_step (O : Oracle) (b : Bool) (q cut : Nat) :
    step O b (inputImage (LayerThresholdInputTM.ready q cut)) =
      some (inputImage { LayerThresholdInputTM.ready q cut with l := none }) :=
  input_step O b rfl

theorem handoff (O : Oracle) (b : Bool) (q cut : Nat) :
    step O b (inputImage { LayerThresholdInputTM.ready q cut with l := none }) =
      some (markImage (ClockedLayerMarkTM.start (ClockedLayerThreshold.markAddress q cut []) (4 * q))) := by
  change some (TM2.Cfg.mk (some (Label.mark .guess)) (.inr none : Register)
    (place inputPhase blank (LayerThresholdInputTM.ready q cut).stk)) = _
  apply congrArg some
  refine congrArg (TM2.Cfg.mk (some (Label.mark .guess)) (.inr none : Register)) ?_
  symm
  apply place_agrees markPhase markSlot_injective
  · intro k
    cases k with
    | remaining => exact place_here inputPhase inputSlot_injective blank _ .marks
    | reverseAddress => exact place_here inputPhase inputSlot_injective blank _ .reversedAddress
    | query => exact place_other inputPhase blank _ _ (fun ⟨_, h⟩ => by cases h)
  · intro k outside
    rcases k with (k | ⟨⟩)
    · calc
        _ = (LayerThresholdInputTM.ready q cut).stk k := place_here inputPhase inputSlot_injective blank _ k
        _ = _ := by
          cases k <;> first | rfl | exact (outside ⟨.remaining, rfl⟩).elim | exact (outside ⟨.reverseAddress, rfl⟩).elim
    · exact (outside ⟨.query, rfl⟩).elim

end NPOracle.OracleDiagonal.RawLayerThresholdTM
