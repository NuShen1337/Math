import Theoretical.Rank.RankComplexityModel
import Theoretical.Machines.Core.ClockedTM2FrameTM
import Theoretical.Machines.Core.ClockedTM2Tiling
import Theoretical.Machines.BitOracle.BitMachineCompose
import Theoretical.Machines.Circuits.CircuitSATRank
import Theoretical.Tiling.TilingCompilationCleanTM

namespace NPOracle.NondeterministicTime

open Turing GridTiling StackMicrostep
open ClockedTM2Budget.Input (baseStart instructions tilingHeader tilingWord tiling_word_acceptance)
open GridTiling.TapeMachine.BinaryClock (counter_side_word_exact)
open GridTiling.TapeMachine.BinaryClock.CounterInputTM (inputWord input_word_polynomial read_header)

theorem PolyReduces.trans {a b c : List Bool → Prop} (ab : PolyReduces a b) (bc : PolyReduces b c) :
    PolyReduces a c := by
  obtain ⟨f, ⟨F⟩, first⟩ := ab
  obtain ⟨g, ⟨G⟩, second⟩ := bc
  exact ⟨fun x => g (f x), ⟨BitMachineCompose.polynomialComposition F G⟩, fun x => (first x).trans (second (f x))⟩

private theorem machine_start_eq (M : Machine) (data : List Bool) :
    M.start data = baseStart M.base.k₀ M.inputAlphabet.symm M.base.main M.base.initialState data := by
  unfold Machine.start baseStart initList
  congr 1
  funext k
  by_cases h : k = M.base.k₀
  · subst k
    simp
  · simp only [dite_eq_right h, Function.update_of_ne h]

theorem machine_tiling (M : Machine) (p : Polynomial Nat) :
    ∃ (header : TilingInput) (f : List Bool → List Bool), Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ data, (∃ side : Nat, readTilingInput (f data) = some {header with side := side}) ∧
        (M.acceptsWithin data (2 ^ p.eval data.length) ↔ TilingLanguage (f data)) := by
  let _ := M.base.kFin
  let _ := M.base.ΛFin
  let _ := M.base.σFin
  let _ := M.workAlphabets
  let _ := M.choiceFinite
  let gen := M.instructions
  let input := M.base.k₀
  let letter := M.inputAlphabet.symm
  let main := M.base.main
  let r := M.base.initialState
  let depth := instructionClock (instructions gen input letter main)
  let header := tilingHeader gen input letter main r M.accept
  let f data := tilingWord gen input letter main r M.accept (p.eval data.length) data
  obtain ⟨compile⟩ := input_word_polynomial header
  refine ⟨header, f, ⟨BitMachineCompose.polynomialComposition (ClockedTM2Budget.FrameTM.polynomialFrame p depth) compile⟩, fun data => ?_⟩
  constructor
  · let bits := ClockedTM2Budget.Input.paddedFrame depth (p.eval data.length) data
    obtain ⟨side, written, _, _⟩ := counter_side_word_exact bits
    refine ⟨ThresholdEncoding.readNat side, ?_⟩
    change readTilingInput (inputWord header bits) = _
    simp only [inputWord, written, Option.getD_some, read_header]
  · unfold Machine.acceptsWithin
    rw [machine_start_eq]
    exact (tiling_word_acceptance gen input letter main r M.accept (p.eval data.length) data).symm

/-- Fixed four-corner rules suffice for the hardness reduction from any
exponentially clocked nondeterministic finite TM₂ language. -/
theorem tiling_hard : NEXP₂Hard TilingLanguage := by
  rintro language ⟨p, M, accepts⟩
  obtain ⟨_, f, timed, correct⟩ := machine_tiling M p
  exact ⟨f, timed, fun data => (accepts data).trans (correct data).2⟩

theorem global_rank_complete : NEXP₂Complete GlobalRankEncoding.Language := by
  refine ⟨RankNondeterministic.global_in_nexp, fun source member => (tiling_hard source member).trans ?_⟩
  exact ⟨reduceTilingGlobal, TilingCompilationCleanTM.polynomial_reduction.1,
    fun word => (TilingCompilationCleanTM.polynomial_reduction.2 word).symm⟩

/-- The hardness witnesses for actual rank always output an encoded
instance obtained by the last-bit construction, even on negative inputs. -/
theorem actual_rank_shallow_last_bit_hard (language : List Bool → Prop) (member : NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ data, (∃ base, ActualRankEncoding.readInstance (f data) = some (ActualRankEncoding.ofLastBit base) ∧ base.formula.depth ≤ 18) ∧
        (language data ↔ ActualRankEncoding.Language (f data)) := by
  obtain ⟨p, M, accepts⟩ := member
  obtain ⟨header, f, ⟨F⟩, correct⟩ := machine_tiling M p
  obtain ⟨⟨G⟩, follows⟩ := TilingActualCompilerCleanTM.polynomial_reduction
  refine ⟨fun data => reduceTilingActual (f data), ⟨BitMachineCompose.polynomialComposition F G⟩, fun data => ?_⟩
  obtain ⟨⟨side, decoded⟩, equivalence⟩ := correct data
  let I := { header with side := side }
  refine ⟨⟨thresholdInstance I.grid true, ?_, (Shallow.output_bounds I.grid).2⟩, (accepts data).trans (equivalence.trans (follows _).symm)⟩
  simp only [reduceTilingActual, decoded, encodeActualTiling, ActualRankEncoding.readInstance_encode, I]

/-- Forgetting the depth certificate leaves a polynomial reduction into
the last-bit instances of the original raw language. -/
theorem actual_rank_last_bit_hard (language : List Bool → Prop) (member : NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ data, (∃ base, ActualRankEncoding.readInstance (f data) = some (ActualRankEncoding.ofLastBit base)) ∧
        (language data ↔ ActualRankEncoding.Language (f data)) := by
  obtain ⟨f, timed, correct⟩ := actual_rank_shallow_last_bit_hard language member
  refine ⟨f, timed, fun data => ?_⟩
  obtain ⟨⟨base, decoded, _⟩, yes⟩ := correct data
  exact ⟨⟨base, decoded⟩, yes⟩

theorem actual_rank_complete : NEXP₂Complete ActualRankEncoding.Language := by
  refine ⟨RankNondeterministic.actual_in_nexp, fun source member => ?_⟩
  obtain ⟨f, proof, correct⟩ := actual_rank_last_bit_hard source member
  exact ⟨f, proof, fun data => (correct data).2⟩

theorem circuit_sat_rank_complete : NEXP₂Complete CircuitSATGeneratorTM.RankLanguage := by
  rw [CircuitSATGeneratorTM.rank_language_eq]
  exact actual_rank_complete

/-- A single four-corner rule table works for every source language in
NEXP₂. Only the encoded side varies with the input. -/
theorem single_fixed_rule_tiling_hard : ∃ header : TilingInput, NEXP₂Hard (FixedTilingLanguage header) := by
  obtain ⟨p, M, accepts⟩ := RankNondeterministic.global_in_nexp
  obtain ⟨header, f, timed, correct⟩ := machine_tiling M p
  refine ⟨header, fun source member => (global_rank_complete.2 source member).trans ?_⟩
  refine ⟨f, timed, fun data => ?_⟩
  obtain ⟨⟨side, parsed⟩, computed⟩ := correct data
  refine (accepts data).trans (computed.trans ?_)
  constructor
  · rintro ⟨I, decode, valid⟩
    have eq : I = {header with side := side} := Option.some.inj (decode.symm.trans parsed)
    exact ⟨side, parsed, eq ▸ valid⟩
  · rintro ⟨side, parsed, valid⟩
    exact ⟨{header with side := side}, parsed, valid⟩

end NPOracle.NondeterministicTime
