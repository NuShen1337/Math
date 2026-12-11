import Theoretical.Machines.Circuits.CircuitSATGeneratorTMModel
import Theoretical.Machines.Circuits.RawCircuitTM
import Theoretical.Tiling.TilingInput

namespace NPOracle.CircuitSATGeneratorTM

open Turing StateTransition ThresholdEncoding

theorem literal_satisfiable (value : Bool) : SAT (literalQuery value) ↔ value = true := by
  have header : readUnary (literalQuery value) = some (0, [false,false,value]) := rfl
  have formula : readFormula 0 3 [false,false,value] = some (.literal value, []) := by
    simp [readFormula]
  constructor
  · rintro ⟨n,body,h,p,read,x,yes⟩
    rw [header, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    change readFormula 0 3 [false,false,value] = some (p, []) at read
    rw [formula, Option.some.injEq, Prod.mk.injEq] at read
    rw [← read.1] at yes
    exact yes
  · intro yes
    exact ⟨0,[false,false,value],header,.literal value,formula,fun i => i.elim0,yes⟩

@[simp] theorem query_satisfiable {n : Nat} (C : BooleanCircuit n) (h : Transcript n) :
    SAT (query C h) ↔ C.eval h = true :=
  literal_satisfiable _

@[simp] theorem query_length {n : Nat} (C : BooleanCircuit n) (h : Transcript n) :
    (query C h).length = 4 := rfl

private theorem image (s : ∀ k : Stack, List (Alphabet k)) (c : RawCircuitTM.Cfg) :
    StackPhaseLink.image evaluation s c = ⟨some (c.l.elim .emit .evaluate), c.var, c.stk⟩ := by
  have h := StackPhaseLink.place_agrees evaluation (fun _ _ h => h) s c.stk c.stk
    (fun _ => rfl) (fun k missing => False.elim (missing ⟨k,rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem initial (bits : List Bool) :
    StackPhaseLink.image evaluation (fun _ => []) (initList RawCircuitTM.machine bits) = initList machine bits :=
  (image _ (initList RawCircuitTM.machine bits)).trans rfl

private theorem emit_literal (answer : Bool) :
    TM2.step instructions (StackPhaseLink.image evaluation (fun _ => []) (haltList RawCircuitTM.machine [answer])) =
      some (haltList machine (literalQuery answer)) := by
  rw [image]
  apply congrArg some
  change TM2.stepAux (instructions .emit) RawCircuitTM.clear (haltList RawCircuitTM.machine [answer]).stk =
    haltList machine (literalQuery answer)
  simp only [instructions, haltList, literalQuery, TM2.stepAux]
  congr
  funext k
  cases k with
  | compiler j => cases j <;> rfl
  | _ => rfl

/-- One finite machine generates and writes the SAT query from the raw
assignment and circuit, with a quadratic clock including evaluation. -/
theorem run_query {n : Nat} (C : BooleanCircuit n) (h : Transcript n) :
    let input := RawCircuitTM.input h (ActualRankEncoding.encodeCircuit C)
    Nonempty (TM2OutputsInTime machine input (some (query C h)) (timeBound input.length)) := by
  let input := RawCircuitTM.input h (ActualRankEncoding.encodeCircuit C)
  let finish := haltList RawCircuitTM.machine [C.eval h]
  let clock := 32*(input.length+1)^2
  have source : Nonempty (EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine input)
      (some finish) clock) := RawCircuitTM.raw_circuit_quadratic C h
  have evaluate := StackPhaseLink.embed_run evaluation (fun _ _ h => h) (fun _ => rfl) (fun _ => [])
    RawCircuitTM.instructions instructions (fun _ => rfl) source
  rw [initial] at evaluate
  obtain ⟨evaluate⟩ := evaluate
  have emit : EvalsToInTime (TM2.step instructions) (StackPhaseLink.image evaluation (fun _ => []) finish)
      (some (haltList machine (query C h))) 1 := ⟨⟨1,emit_literal (C.eval h)⟩,le_rfl⟩
  have run := EvalsToInTime.trans (TM2.step instructions) clock 1 _ _ _ evaluate emit
  rw [Nat.add_comm] at run
  exact ⟨run⟩

/-- A circuit-encoded local rule may be interpreted as a polynomial-time
SAT query generator with the same true histories. -/
theorem generated_system (I : ActualRankEncoding.Instance) : generatedSystem I = I.system := by
  funext i h
  exact propext (query_satisfiable (I.localCircuit i) h)

/-- The same wire instance has the same accepted threshold when its local
circuit fields are used as SAT query generators. -/
theorem generated_accepts (I : ActualRankEncoding.Instance) :
    (Respects I.signs.graph (generatedSystem I) ∧
      RankAtLeast I.signs.graph I.outputCircuit.eval (generatedSystem I) I.threshold) ↔
      ActualRankEncoding.Accepts I := by
  rw [generated_system]
  rfl

/-- The fixed-last-bit tiling reduction can use these uniform SAT query
generators for every local rule, including the nonconstant last rule. -/
theorem tiling_sat_language (bits : List Bool) :
    (∃ I, ActualRankEncoding.readInstance (GridTiling.reduceTilingActual bits) = some I ∧
      Respects I.signs.graph (generatedSystem I) ∧
      RankAtLeast I.signs.graph I.outputCircuit.eval (generatedSystem I) I.threshold) ↔
      GridTiling.TilingLanguage bits := by
  simp only [generated_accepts]
  exact (GridTiling.reduceTilingActual_correct bits).1

end NPOracle.CircuitSATGeneratorTM
