import Theoretical.Rank.RankPairTMModel

namespace NPOracle.RankPairsTM

open Turing

inductive CopySource where
  | anchor | signs
  deriving DecidableEq

instance : Fintype CopySource := Fintype.ofList [.anchor, .signs] (by intro s; cases s <;> simp)

inductive Cleanup where
  | deltas | positive | negative
  deriving DecidableEq

instance : Fintype Cleanup := Fintype.ofList [.deltas, .positive, .negative] (by intro s; cases s <;> simp)

inductive Stack where
  | witness | anchorsSeen | laterSeen | width | reversed | anchor | signs | copyScratch
  | pair (stack : RankPairTM.Stack)
  deriving DecidableEq, Fintype

inductive Label where
  | outer | inner | readWord (right : Bool) | prepareWord (right : Bool)
  | copy (src : CopySource) | restoreCopy (src : CopySource)
  | pair (label : RankPairTM.Label) | afterPair | clean (which : Cleanup)
  | restoreLater | clearAnchor | restoreWitness
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .width => Unit
  | .pair k => RankPairTM.Alphabet k
  | _ => Bool

structure Register where
  pair : RankPairTM.Register := RankPairTM.clear
  okay : Bool := true
  bit : Option Bool := none
  deriving Fintype

def status (ok : Bool) : Register := { okay := ok }

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun r => status r.okay) (.goto fun _ => l)

def reject : Code := .load (fun _ => status false) .halt

def journal (right : Bool) : Stack := if right then .laterSeen else .anchorsSeen

theorem journalAlphabet (right : Bool) : Bool = Alphabet (journal right) := by cases right <;> rfl

def source : CopySource → Stack
  | .anchor => .anchor
  | .signs => .signs

def target : CopySource → Stack
  | .anchor => .pair .left
  | .signs => .pair .signs

theorem sourceAlphabet (src : CopySource) : Bool = Alphabet (source src) := by cases src <;> rfl

theorem targetAlphabet (src : CopySource) : Bool = Alphabet (target src) := by cases src <;> rfl

def afterCopy : CopySource → Label
  | .anchor => .copy .signs
  | .signs => .pair .loadPair

def cleanStack : Cleanup → RankPairTM.Stack
  | .deltas => .past
  | .positive => .positiveMarks
  | .negative => .negativeMarks

def afterClean : Cleanup → Label
  | .deltas => .clean .positive
  | .positive => .clean .negative
  | .negative => .inner

def liftPair : RankPairTM.Code → Code
  | .push k f q => .push (.pair k) (fun r => f r.pair) (liftPair q)
  | .peek k f q => .peek (.pair k) (fun r v => { r with pair := f r.pair v }) (liftPair q)
  | .pop k f q => .pop (.pair k) (fun r v => { r with pair := f r.pair v }) (liftPair q)
  | .load f q => .load (fun r => { r with pair := f r.pair }) (liftPair q)
  | .branch f p q => .branch (fun r => f r.pair) (liftPair p) (liftPair q)
  | .goto f => .goto fun r => .pair (f r.pair)
  | .halt => .goto fun _ => .afterPair

def transfer (k₁ k₂ : Stack) (h₁ : Bool = Alphabet k₁) (h₂ : Bool = Alphabet k₂) (l next : Label) : Code :=
  .pop k₁ (fun r b => { r with bit := b.map (cast h₁.symm) })
    (.branch (fun r => r.bit.isSome) (.push k₂ (fun r => cast h₂ (r.bit.getD false)) (jump l)) (jump next))

/-- An outer scan removes one anchor row. An inner scan compares it with
each subsequent row and then restores that suffix. The sign planes and
anchor row are copied for each comparison, so the subprogram can consume
its input without affecting either scan. -/
def instructions : Label → Code
  | .outer =>
    .peek .witness (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isNone) (jump .restoreWitness)
        (.peek .width (fun r u => { r with bit := u.map fun _ => true })
          (.branch (fun r => r.bit.isSome) (jump (.readWord false)) reject)))
  | .inner =>
    .peek .witness (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (jump (.readWord true)) (jump .restoreLater))
  | .readWord right =>
    .pop .width (fun r u => { r with bit := u.map fun _ => true })
      (.branch (fun r => r.bit.isSome)
        (.pop .witness (fun r b => { r with bit := b })
          (.branch (fun r => r.bit.isSome)
            (.push .reversed (fun r => r.bit.getD false)
              (.push (journal right) (fun r => cast (journalAlphabet right) (r.bit.getD false))
                (jump (.readWord right)))) reject))
        (jump (.prepareWord right)))
  | .prepareWord right =>
    .pop .reversed (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .width (fun _ => ())
          (if right then .push (.pair .right) (fun r => r.bit.getD false) (jump (.prepareWord true))
           else .push .anchor (fun r => r.bit.getD false) (jump (.prepareWord false))))
        (jump (if right then .copy .anchor else .inner)))
  | .copy src =>
    transfer (source src) .copyScratch (sourceAlphabet src) rfl (.copy src) (.restoreCopy src)
  | .restoreCopy src =>
    .pop .copyScratch (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push (source src) (fun r => cast (sourceAlphabet src) (r.bit.getD false))
          (.push (target src) (fun r => cast (targetAlphabet src) (r.bit.getD false))
            (jump (.restoreCopy src))))
        (jump (afterCopy src)))
  | .pair l => liftPair (RankPairTM.instructions l)
  | .afterPair => .load (fun r => { r with okay := r.okay && r.pair.accepted }) (jump (.clean .deltas))
  | .clean which =>
    .pop (.pair (cleanStack which)) (fun r b => { r with bit := b.map fun _ => true })
      (.branch (fun r => r.bit.isSome) (jump (.clean which)) (jump (afterClean which)))
  | .restoreLater => transfer .laterSeen .witness rfl rfl .restoreLater .clearAnchor
  | .clearAnchor =>
    .pop .anchor (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (jump .clearAnchor) (jump .outer))
  | .restoreWitness =>
    .pop .anchorsSeen (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome) (.push .witness (fun r => r.bit.getD false) (jump .restoreWitness))
        (.load (fun r => status r.okay) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .witness
  k₁ := .witness
  Γ := Alphabet
  Λ := Label
  main := .outer
  σ := Register
  initialState := status true
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  witness : List Bool := []
  anchorsSeen : List Bool := []
  laterSeen : List Bool := []
  width : List Unit := []
  reversed : List Bool := []
  anchor : List Bool := []
  signs : List Bool := []
  copyScratch : List Bool := []

def stores (s : Stacks) (p : (k : RankPairTM.Stack) → List (RankPairTM.Alphabet k)) :
    (k : Stack) → List (Alphabet k)
  | .witness => s.witness
  | .anchorsSeen => s.anchorsSeen
  | .laterSeen => s.laterSeen
  | .width => s.width
  | .reversed => s.reversed
  | .anchor => s.anchor
  | .signs => s.signs
  | .copyScratch => s.copyScratch
  | .pair k => p k

def config (l : Option Label) (r : Register) (s : Stacks)
    (p : (k : RankPairTM.Stack) → List (RankPairTM.Alphabet k)) : TM2.Cfg Alphabet Label Register :=
  ⟨l, r, stores s p⟩

def ready (l : Label) (ok : Bool) (s : Stacks) (p : RankPairTM.Stacks := {}) : Cfg :=
  config (some l) (status ok) s (RankPairTM.stores p)

def start (n : Nat) (signs bits : List Bool) : Cfg :=
  ready .outer true { width := List.replicate n (), signs := signs, witness := bits }

def final (n : Nat) (signs bits : List Bool) (ok : Bool) : Cfg :=
  config none (status ok) { width := List.replicate n (), signs := signs, witness := bits } (fun _ => [])

def accepted (c : Cfg) : Bool := (show Register from c.var).okay

def witnessTape (c : Cfg) : List Bool := c.stk .witness

def signTape (c : Cfg) : List Bool := c.stk .signs

def chronologicalTest {n rows : Nat} (G : CertificateVerifier.Signs n) (v : Fin rows → Transcript n) : Bool :=
  (List.finRange rows).all fun i => (List.finRange rows).all fun j =>
    CertificateVerifier.implies (decide (i < j)) (CertificateVerifier.pairTest G (v i) (v j))

def pairCost (n : Nat) : Nat := RankPairTM.timeBound n + 7 * n + 4 * (n * n) + 11

def timeBound (n rows : Nat) : Nat := rows * (4 * n + 6 + rows * (pairCost n + n)) + 2

end NPOracle.RankPairsTM
