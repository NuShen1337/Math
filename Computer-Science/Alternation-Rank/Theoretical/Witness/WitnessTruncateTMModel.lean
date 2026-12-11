import Theoretical.Rank.PolynomialWitnessModel
import Theoretical.Rank.RankWitnessPackTMModel
import Theoretical.Machines.Core.UnaryHornerTMModel

namespace NPOracle.WitnessTruncateTM

open Turing

abbrev Slot := RankWitnessPackTM.Stack ⊕ Option UnaryHornerTM.Slot

abbrev Alphabet : Slot → Type
  | .inl k => RankWitnessPackTM.Alphabet k
  | .inr _ => Bool

abbrev raw : Slot := .inl .output
abbrev rev : Slot := .inl .reversed
abbrev data : Slot := .inl .instanceBits
abbrev counter : Slot := .inr none
abbrev base : Slot := .inr (some (.inl false))

def active (p : Nat) : Slot := .inr (some (.inr (UnaryHornerTM.finalSlot p false)))

inductive Label (n : Nat) where
  | unary | split | restoreData
  | evaluate (l : UnaryHornerTM.Label n)
  | takeStart | take | discard | restoreWitness | clearBase
  | pack (l : RankWitnessPackTM.Label) | finish
  deriving Fintype

abbrev Register := Option Bool
abbrev Code (n : Nat) := TM2.Stmt Alphabet (Label n) Register
abbrev Cfg (n : Nat) := TM2.Cfg Alphabet (Label n) Register

def hornerPhase (n : Nat) : StackPhaseLink.Phase UnaryHornerTM.Alphabet (UnaryHornerTM.Label n)
    Bool Alphabet (Label n) Register where
  slot k := .inr (some k)
  alphabet _ := rfl
  load s := s.getD false
  save := some
  label := .evaluate
  stop := .takeStart

def packPhase (n : Nat) : StackPhaseLink.Phase RankWitnessPackTM.Alphabet RankWitnessPackTM.Label
    Register Alphabet (Label n) Register where
  slot := .inl
  alphabet _ := rfl
  load := id
  save := id
  label := .pack
  stop := .finish

def jump {n : Nat} (label : Label n) : Code n := .load (fun _ => none) (.goto fun _ => label)

def branchPop {n : Nat} (k : Slot) (alphabet : Alphabet k = Bool) (yes no : Code n) : Code n :=
  .pop k (fun _ b => b.map (cast alphabet)) (.branch Option.isSome yes no)

def instructions (cs : List Nat) : Label cs.length → Code cs.length
  | .unary => branchPop raw rfl
      (.branch (fun b => b.getD false)
        (.push counter (fun _ => true) (.push base (fun _ => true) (jump .unary))) (jump .split)) (jump .split)
  | .split => branchPop counter rfl
      (branchPop raw rfl (.push rev (·.getD false) (jump .split)) (jump .split)) (jump .restoreData)
  | .restoreData => branchPop rev rfl
      (.push data (·.getD false) (jump .restoreData))
      (.load (fun _ => some false) (.goto fun _ => .evaluate (.enter 0 false)))
  | .evaluate l => StackPhaseLink.code (hornerPhase cs.length) (UnaryHornerTM.instructions cs l)
  | .takeStart => jump .take
  | .take => branchPop (active cs.length) (by unfold active; rfl)
      (branchPop raw rfl (.push rev (·.getD false) (jump .take)) (jump .take)) (jump .discard)
  | .discard => branchPop raw rfl (jump .discard) (jump .restoreWitness)
  | .restoreWitness => branchPop rev rfl (.push raw (·.getD false) (jump .restoreWitness)) (jump .clearBase)
  | .clearBase => branchPop base rfl (jump .clearBase) (jump (.pack .scan))
  | .pack l => StackPhaseLink.code (packPhase cs.length) (RankWitnessPackTM.instructions l)
  | .finish => .load (fun _ => none) .halt

abbrev machine (cs : List Nat) : FinTM2 where
  K := Slot
  k₀ := raw
  k₁ := raw
  Γ := Alphabet
  Λ := Label cs.length
  main := .unary
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions cs

structure Words where
  raw : List Bool := []
  reversed : List Bool := []
  data : List Bool := []
  count : List Bool := []
  horner : UnaryHornerTM.Slot → List Bool := fun _ => []

def tapes (w : Words) : ∀ k, List (Alphabet k)
  | .inl .output => w.raw
  | .inl .reversed => w.reversed
  | .inl .instanceBits => w.data
  | .inl .length => []
  | .inr none => w.count
  | .inr (some k) => w.horner k

def ready {n : Nat} (l : Label n) (w : Words) : Cfg n := ⟨some l,none,tapes w⟩

def boundTapes (n width slot : Nat) : UnaryHornerTM.Slot → List Bool :=
  (UnaryHornerTM.config (n := n) none (UnaryHornerTM.finalSlot n false) width slot 0).stk

end NPOracle.WitnessTruncateTM
