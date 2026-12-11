import Theoretical.Machines.Core.TM2ClockCircuitModel
import Theoretical.Hierarchy.Toda.TodaCircuitWordModel

namespace NPOracle.TodaExistential.Timed

open Turing StateTransition BoundedTM2

/-- A binary verifier with explicit finite transition tables. Every
work alphabet has a finite enumeration. -/
structure Verifier where
  tm : FinTM2
  input : tm.Γ tm.k₀ ≃ Bool
  output : tm.Γ tm.k₁ ≃ Bool
  stackEnum : Enumeration tm.K
  labelEnum : Enumeration tm.Λ
  regEnum : Enumeration tm.σ
  symbolEnum : ∀ k, Enumeration (tm.Γ k)
  labelEq : DecidableEq tm.Λ
  regEq : DecidableEq tm.σ
  symbolEq : ∀ k, DecidableEq (tm.Γ k)

attribute [local instance] Verifier.stackEnum Verifier.labelEnum Verifier.regEnum Verifier.symbolEnum
  Verifier.labelEq Verifier.regEq Verifier.symbolEq

namespace Verifier

variable (V : Verifier)

def start {n : Nat} (fixed : List Bool) (x : Transcript n) : V.tm.Cfg :=
  initList V.tm ((fixed ++ List.ofFn x).map V.input.symm)

def Runs {n : Nat} (ticks : Nat) (fixed : List Bool) (x : Transcript n) (answer : Bool) : Prop :=
  ∃ finish : V.tm.Cfg, Nonempty (EvalsToInTime V.tm.step (V.start fixed x) (some finish) ticks) ∧
    finish.l = none ∧ finish.stk V.tm.k₁ = [V.output.symm answer]

def inputCell (fixed : List Bool) (n i : Nat) (z : Option (V.tm.Γ V.tm.k₀)) : UnboundedFormula (Fin n) :=
  if h : i < fixed.length then .literal (decide (some (V.input.symm fixed[i]) = z))
  else if h : i - fixed.length < n then
    .select (.input ⟨i - fixed.length, h⟩) (.literal (decide (some (V.input.symm true) = z)))
      (.literal (decide (some (V.input.symm false) = z)))
  else .literal (decide (none = z))

def capacity (fixed : List Bool) (n ticks : Nat) :=
  fixed.length + n + ticks * machinePushBound V.tm + 1

def initial (fixed : List Bool) (n ticks : Nat) :
    ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ (V.capacity fixed n ticks) (Fin n) where
  label l := .literal (decide (some V.tm.main = l))
  register r := .literal (decide (V.tm.initialState = r))
  cells k i z := if h : k = V.tm.k₀ then V.inputCell fixed n i.val (h ▸ z) else .literal (decide (none = z))

def readout (fixed : List Bool) (n ticks : Nat) :
    ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ (V.capacity fixed n ticks) :=
  .inr (.inr ⟨V.tm.k₁, ⟨0, Nat.succ_pos _⟩, some (V.output.symm true)⟩)

def circuit (fixed : List Bool) (n ticks : Nat) : BooleanCircuit n :=
  clockCircuit V.tm.m ticks (V.initial fixed n ticks) (V.readout fixed n ticks)

def cellBase : Nat := (Enumeration.entries (A := Option V.tm.Λ)).length +
  (Enumeration.entries (A := V.tm.σ)).length

def cellFactor : Nat :=
  ((Enumeration.entries (A := V.tm.K)).map fun k => (Enumeration.entries (A := Option (V.tm.Γ k))).length).sum

def gateMax : Nat := max 8 (stepSizeBound V.tm.m 1)

end Verifier
end NPOracle.TodaExistential.Timed
