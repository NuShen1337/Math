import Theoretical.Machines.BitOracle.BitOracleAppendInput
import Theoretical.Machines.BitOracle.BitMachineClean
import Theoretical.Machines.SAT.RawSATBatchTimedReply
import Theoretical.Machines.SAT.RawSATBatchMachineModel

namespace NPOracle.BitGeneratorRetain

open Turing StateTransition Polynomial BitOracleTime

private abbrev identity : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => .halt

private noncomputable def identityProgram : TM2ComputableInPolyTime id id (id : List Bool → List Bool) where
  tm := identity
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun input := by
    have step : identity.step (initList identity (input.map id)) = some (haltList identity (input.map id)) := by
      refine congrArg (fun tape => some (TM2.Cfg.mk (none : Option Unit) () tape)) ?_
      funext k
      cases k
      rfl
    exact ⟨⟨1, step⟩, by simp⟩

private def silent (g : SATQueryCertificate.Generator) : Machine where
  base := g.machine
  inputAlphabet := Equiv.cast g.inputBool
  outputAlphabet := Equiv.cast g.outputBool
  queryStack := g.machine.k₀
  queryAlphabet := Equiv.cast g.inputBool
  calls := fun _ => false
  resume := fun _ _ => .halt

private theorem step_no_calls (M : Machine) (quiet : ∀ l, M.calls l = false) (oracle : List Bool → Bool) :
    M.step oracle = M.base.step := by
  funext c
  obtain ⟨l, reg, stk⟩ := c
  cases l with
  | none => rfl
  | some l =>
    simp [Machine.step, quiet]
    rfl

private theorem silent_runs (g : SATQueryCertificate.Generator) (language : List Bool → Prop) :
    ComputesIn (silent g) language g.clock g.generate := by
  let prog := RawSATBatch.timedGenerator g
  intro input
  let result : List (g.machine.Γ g.machine.k₁) := (g.generate input).map (Equiv.cast g.outputBool).symm
  refine ⟨haltList g.machine result, ?_, rfl, ?_⟩
  · have quiet := step_no_calls (silent g) (fun _ => rfl) (characteristic language)
    rw [quiet]
    exact ⟨prog.outputsFun input⟩
  · change ((haltList g.machine result).stk g.machine.k₁).map (Equiv.cast g.outputBool) = _
    rw [BitMachineCompose.halt_at]
    simp [result, List.map_map, Function.comp_def]

private def retainingMachine (g : SATQueryCertificate.Generator) : Machine :=
  BitOracleAppendInput.machine (silent g) identity g.inputBool g.outputBool rfl (Equiv.refl Bool)

private noncomputable def retainingTime (g : SATQueryCertificate.Generator) : Polynomial Nat :=
  g.clock + (1 : Polynomial Nat).comp (X + RawSATBatch.generatorSize g) +
    C 4 * X + C 2 * RawSATBatch.generatorSize g + C 11

private theorem retaining_runs (g : SATQueryCertificate.Generator) :
    ComputesIn (retainingMachine g) (fun _ => False) (retainingTime g) (fun bits => bits ++ g.generate bits) :=
  BitOracleAppendInput.polynomial_append_input (silent g) (fun _ => False) g.clock (RawSATBatch.generatorSize g)
    (silent_runs g _) (BitMachineCompose.output_length (RawSATBatch.timedGenerator g)) g.inputBool g.outputBool rfl rfl
    identityProgram rfl rfl

private theorem normalized_run (g : SATQueryCertificate.Generator) (bits : List Bool) :
    let m := (retainingMachine g).base
    Nonempty (TM2OutputsInTime (BitMachineClean.machine m (BitMachineClean.workSlots m)) bits
      (some (bits ++ g.generate bits)) ((BitMachineClean.clock m (retainingTime g)).eval bits.length)) := by
  let a := retainingMachine g
  obtain ⟨terminal, actual, halt, output⟩ := retaining_runs g bits
  have ordinary : Nonempty (EvalsToInTime a.base.step
      (initList a.base bits) (some terminal) ((retainingTime g).eval bits.length)) := by
    have quiet (l : a.base.Λ) : a.calls l = false := by cases l <;> rfl
    have ordinary := step_no_calls a quiet (characteristic (fun _ => False))
    have loaded : initList a.base (bits.map id) = initList a.base bits :=
      congrArg (fun raw : List Bool => initList a.base raw) (List.map_id bits)
    have run : Nonempty (EvalsToInTime (a.step (characteristic (fun _ => False)))
        (initList a.base (bits.map id)) (some terminal) ((retainingTime g).eval bits.length)) := actual
    rw [loaded, ordinary] at run
    exact run
  have outputWord : terminal.stk a.base.k₁ = bits ++ g.generate bits :=
    (List.map_id (terminal.stk a.base.k₁)).symm.trans output
  have clean := BitMachineClean.clean_clock a.base bits terminal ((retainingTime g).eval bits.length) ordinary halt
  rw [outputWord] at clean
  change Nonempty (TM2OutputsInTime (BitMachineClean.machine a.base (BitMachineClean.workSlots a.base)) bits
    (some (bits ++ g.generate bits)) ((BitMachineClean.clock a.base (retainingTime g)).eval bits.length))
  have cap : (BitMachineClean.clock a.base (retainingTime g)).eval bits.length =
      (retainingTime g).eval bits.length + (BitMachineClean.workSlots a.base).length *
        (bits.length + (retainingTime g).eval bits.length * StackRunSize.machineBound a.base + 1) + 3 := by
    simp [BitMachineClean.clock]
  rw [cap]
  exact clean

/-- Retain the entire input and append the generator output. The
compiled deterministic machine uses mathlib's clean output convention. -/
noncomputable def retain (g : SATQueryCertificate.Generator) : SATQueryCertificate.Generator where
  machine := BitMachineClean.machine (retainingMachine g).base (BitMachineClean.workSlots (retainingMachine g).base)
  inputBool := rfl
  outputBool := rfl
  generate bits := bits ++ g.generate bits
  clock := BitMachineClean.clock (retainingMachine g).base (retainingTime g)
  runs := normalized_run g

end NPOracle.BitGeneratorRetain
