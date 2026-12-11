import Theoretical.Rank.RankComplexityModel
import Theoretical.Rank.RankThresholdSearchModel

namespace NPOracle.BitOracleTime

open Turing StateTransition

structure Machine where
  base : FinTM2
  inputAlphabet : base.Γ base.k₀ ≃ Bool
  outputAlphabet : base.Γ base.k₁ ≃ Bool
  queryStack : base.K
  queryAlphabet : base.Γ queryStack ≃ Bool
  calls : base.Λ → Bool
  resume : base.Λ → Bool → TM2.Stmt base.Γ base.Λ base.σ

def Machine.step (M : Machine) (oracle : List Bool → Bool) (c : M.base.Cfg) : Option M.base.Cfg :=
  match c.l with
  | none => none
  | some label =>
    if M.calls label then
      some (TM2.stepAux (M.resume label (oracle ((c.stk M.queryStack).map M.queryAlphabet))) c.var c.stk)
    else M.base.step c

noncomputable def characteristic (language : List Bool → Prop) (word : List Bool) : Bool :=
  @decide (language word) (Classical.propDecidable _)

def ComputesIn (M : Machine) (language : List Bool → Prop) (time : Polynomial Nat) (f : List Bool → List Bool) : Prop :=
  ∀ input, ∃ c, Nonempty (EvalsToInTime (M.step (characteristic language))
    (initList M.base (input.map M.inputAlphabet.symm)) (some c) (time.eval input.length)) ∧
    c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = f input

def FPWithNEXP₂ (f : List Bool → List Bool) : Prop :=
  ∃ language, NondeterministicTime.NEXP₂ language ∧ ∃ (M : Machine) (time : Polynomial Nat), ComputesIn M language time f

noncomputable def actualRankBits (input : List Bool) : List Bool :=
  let width := ((ActualRankEncoding.readInstance input).map ActualRankEncoding.Instance.queries).getD 0
  List.ofFn (binaryTranscript width ((ActualRankEncoding.exactValueProgram input).eval (characteristic ActualRankEncoding.Language)))

noncomputable def globalRankBits (input : List Bool) : List Bool :=
  let width := ((GlobalRankEncoding.readInstance input).map GlobalRankEncoding.Instance.queries).getD 0
  List.ofFn (binaryTranscript width ((GlobalRankEncoding.exactValueProgram input).eval (characteristic GlobalRankEncoding.Language)))

end NPOracle.BitOracleTime
