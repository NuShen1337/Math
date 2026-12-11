import Theoretical.Hierarchy.Advice.AdaptiveSATShiftTMModel

namespace NPOracle.SATSelectBundleTM

open Turing AdaptiveSATBlocks

inductive Part where
  | shift | trace | yes
  deriving DecidableEq

instance : Fintype Part := Fintype.ofList [.shift,.trace,.yes] (by intro k; cases k <;> simp)

abbrev Stack := (Part × FixedBlockSelectTM.Stack) ⊕ Option AdaptiveSATShiftTM.Aux
abbrev Alphabet : Stack → Type
  | .inl (_,k) => FixedBlockSelectTM.Alphabet k
  | .inr _ => Bool

abbrev Label := FirstSetBitTM.Label ⊕ ((Part × FixedBlockSelectTM.Label) ⊕
  (AdaptiveTapeXorTM.Label ⊕ Option Part))
abbrev Register := Option Bool ⊕ (FixedBlockSelectTM.Register ⊕ AdaptiveTapeXorTM.Register)
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)
abbrev Rows := Part → FixedBlockSelectTM.Cfg

def rowPhase (p : Part) : StackPhaseLink.Phase FixedBlockSelectTM.Alphabet FixedBlockSelectTM.Label
    FixedBlockSelectTM.Register Alphabet Label Register where
  slot k := .inl (p,k)
  alphabet _ := rfl
  label l := .inr (.inl (p,l))
  stop := .inr (.inr (.inr (some p)))
  load := Sum.elim (fun _ => {}) (Sum.elim id (fun _ => {}))
  save r := .inr (.inl r)

def xorSlot : AdaptiveTapeXorTM.Stack → Stack
  | .tape => .inr (some .tape)
  | .translate => .inl (.shift,.output)
  | .reversed => .inr (some .reversed)
  | .output => .inr (some .output)

def xorPhase : StackPhaseLink.Phase (fun _ : AdaptiveTapeXorTM.Stack => Bool)
    AdaptiveTapeXorTM.Label AdaptiveTapeXorTM.Register Alphabet Label Register where
  slot := xorSlot
  alphabet k := by cases k <;> rfl
  label l := .inr (.inr (.inl l))
  stop := .inr (.inr (.inr none))
  load := Sum.elim (fun _ => {}) (Sum.elim (fun _ => {}) id)
  save r := .inr (.inr r)

def enter (p : Part) : Code :=
  .load (fun _ => .inr (.inl {})) (.goto fun _ => .inr (.inl (p,.choose)))

def jump (l : FirstSetBitTM.Label) : Code := .load (fun _ => .inl none) (.goto fun _ => .inl l)

def instructions : Label → Code
  | .inl .scan =>
    .pop (.inr none) (fun _ b => .inl b)
      (.branch (fun r => r.getLeft?.join == some true) (enter .shift)
        (.branch (fun r => r.getLeft?.join == some false)
          (.push (.inl (.shift,.index)) (fun _ => ())
            (.push (.inl (.trace,.index)) (fun _ => ())
              (.push (.inl (.yes,.index)) (fun _ => ()) (jump .scan))))
          (jump .clear)))
  | .inl .clear =>
    .pop (.inl (.shift,.index)) (fun _ u => .inl (some u.isSome))
      (.branch (fun r => r.getLeft?.join == some true)
        (.pop (.inl (.trace,.index)) (fun r _ => r)
          (.pop (.inl (.yes,.index)) (fun r _ => r) (jump .clear)))
        (enter .shift))
  | .inr (.inl (p,l)) => StackPhaseLink.code (rowPhase p) (FixedBlockSelectTM.instructions l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code xorPhase (AdaptiveTapeXorTM.instructions l)
  | .inr (.inr (.inr (some .shift))) => enter .trace
  | .inr (.inr (.inr (some .trace))) => enter .yes
  | .inr (.inr (.inr (some .yes))) =>
      .load (fun _ => .inr (.inr {})) (.goto fun _ => .inr (.inr (.inl .xorBits)))
  | .inr (.inr (.inr none)) => .load (fun _ => .inl none) .halt

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .inr none
  k₁ := .inr (some .output)
  main := .inl .scan
  initialState := .inl none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def bank (mask random : List Bool) (rows : Rows) : Tapes
  | .inl (p,k) => (rows p).stk k
  | .inr none => mask
  | .inr (some .tape) => random
  | _ => []

structure Tables where
  shifts : List Bool
  traces : List Bool
  witnesses : List Bool
  tapeSize : Nat
  slots : Nat
  rowSize : Nat

def initial (t : Tables) (n : Nat) : Rows
  | .shift => FixedBlockSelectTM.start t.shifts t.tapeSize n
  | .trace => FixedBlockSelectTM.start t.traces t.slots n
  | .yes => FixedBlockSelectTM.start t.witnesses t.rowSize n

def looking (l : FirstSetBitTM.Label) (mask random : List Bool) (t : Tables) (n : Nat) : Cfg :=
  ⟨some (.inl l), .inl none, bank mask random (initial t n)⟩

def start (mask random : List Bool) (t : Tables) : Cfg := looking .scan mask random t 0

def timeBound (s : Layout) : Nat :=
  FirstSetBitTM.timeBound s.shifts + s.shifts * (2 * s.tapeSize + 3) + 1 +
    s.shifts * (2 * s.slots + 3) + 1 + s.shifts * (2 * (s.slots * s.witness) + 3) + 1 +
    2 * (s.tapeSize + 1) + 1

end NPOracle.SATSelectBundleTM
