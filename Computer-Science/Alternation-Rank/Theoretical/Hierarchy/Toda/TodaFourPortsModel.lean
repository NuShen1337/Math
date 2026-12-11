import Theoretical.Hierarchy.Advice.ThreeBlockTimeModel
import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Hierarchy.Toda.TodaHierarchyModel

namespace NPOracle.TodaExistential.Timed.Ports

open Turing ThreeBlockTime

def packet (w : List Bool) := w.reverse.flatMap (fun b => [true,b]) ++ [false]

def pack (w a b c : List Bool) := packet w ++ (packet a ++ (packet b ++ packet c))

variable (V : ThreeBlockTime.Verifier)

abbrev Slot := Option V.tm.K
abbrev Alphabet : Slot V → Type
  | none => Bool
  | some k => V.tm.Γ k
abbrev Label := Option (Fin 4 ⊕ V.tm.Λ)
abbrev Reg := Option Bool × V.tm.σ
abbrev Code := TM2.Stmt (Alphabet V) (Label V) (Reg V)
abbrev Cfg := TM2.Cfg (Alphabet V) (Label V) (Reg V)
abbrev Bank := (k : V.tm.K) → List (V.tm.Γ k)

def phase : StackPhaseLink.Phase V.tm.Γ V.tm.Λ V.tm.σ (Alphabet V) (Label V) (Reg V) where
  slot := some
  alphabet _ := rfl
  load := Prod.snd
  save r := (none,r)
  label l := some (.inr l)
  stop := none

def next : Fin 4 → Label V
  | 0 => some (.inl 1)
  | 1 => some (.inl 2)
  | 2 => some (.inl 3)
  | _ => some (.inr V.tm.main)

def jump (l : Label V) : Code V := .load (fun _ => (none,V.tm.initialState)) (.goto fun _ => l)

def instructions : Label V → Code V
  | none => .halt
  | some (.inr l) => StackPhaseLink.code (phase V) (V.tm.m l)
  | some (.inl i) =>
    .pop none (fun r b => (b,r.2)) (.branch (fun r => r.1.getD false)
      (.pop none (fun r b => (b,r.2))
        (.push (some (V.port i)) (fun r => cast (V.binary i).symm (r.1.getD false)) (jump V (some (.inl i)))))
      (jump V (next V i)))

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine : FinTM2 where
  K := Slot V
  k₀ := none
  k₁ := some V.tm.k₁
  Γ := Alphabet V
  Λ := Label V
  main := some (.inl 0)
  σ := Reg V
  initialState := (none,V.tm.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions V

def tapes (data : List Bool) (s : Bank V) : (k : Slot V) → List (Alphabet V k)
  | none => data
  | some k => s k

def cfg (l : Label V) (data : List Bool) (s : Bank V) : Cfg V :=
  ⟨some l,(none,V.tm.initialState),tapes V data s⟩

def fill (s : Bank V) (i : Fin 4) (w : List Bool) : Bank V :=
  Function.update s (V.port i) (w.map (cast (V.binary i).symm))

def raw (w a b c : List Bool) := fixedInput w ++ (a ++ (b ++ c))

end NPOracle.TodaExistential.Timed.Ports
