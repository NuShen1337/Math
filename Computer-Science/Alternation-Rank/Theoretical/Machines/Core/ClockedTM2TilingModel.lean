import Theoretical.Machines.Core.ClockedTM2InputModel
import Theoretical.Machines.Core.StackMicrostepRunModel
import Theoretical.Machines.Core.StackMicrostepPayloadModel
import Theoretical.Tiling.TilingCounterInputTMModel

namespace NPOracle.ClockedTM2Budget.Input

open Turing GridTiling StackMicrostep
open GridTiling.TapeMachine.BinaryClock.CounterInputTM (inputWord)

variable {K Λ σ Choice : Type} {Γ : K → Type}

def accepts (test : σ → Bool) (r : Machine.Register σ) : Bool := !r.rejected && test r.base

def padding (depth exponent length : Nat) : List Bool :=
  List.replicate (4 * (exponent + length + depth + 10)) false

def paddedFrame (depth exponent : Nat) (data : List Bool) : List Bool :=
  inputFrame exponent data (padding depth exponent data.length)

variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype Choice] [Fintype σ] [∀ k, Fintype (Γ k)]

noncomputable def tilingHeader (program : Program Γ Λ σ Choice) (input : K) (letter : Bool → Γ input)
    (main : Λ) (r : σ) (test : σ → Bool) : TilingInput :=
  payloadInput (program := instructions program input letter main) 0 (.inl .raw) id .seed
    ⟨r, none, false⟩ (accepts test) (Fintype.equivFin _)

noncomputable def tilingWord (program : Program Γ Λ σ Choice) (input : K) (letter : Bool → Γ input)
    (main : Λ) (r : σ) (test : σ → Bool) (exponent : Nat) (data : List Bool) : List Bool :=
  inputWord (tilingHeader program input letter main r test)
    (paddedFrame (instructionClock (instructions program input letter main)) exponent data)

end NPOracle.ClockedTM2Budget.Input
