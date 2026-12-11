import Theoretical.Tiling.TilingTilePayloadTMModel

namespace NPOracle.GridTiling.TilingTileAdvanceTM

open Turing StateTransition

abbrev Half := TilingEqualityFlagsTM.Half
abbrev PayloadStack := TilingTilePayloadTM.Stack

def testCount : Option Matching → Half → PayloadStack
  | none, half => .checks (.identity (.flags (.count half)))
  | some m, half => .checks (.matching m (.checks (.schedule (.flags (.count half)))))

def cornerSlot : PayloadStack := .legal (.inl .corner)

inductive Stack where
  | seed (k : PayloadStack) | remaining | untilCorner
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .seed k => TilingTilePayloadTM.Alphabet k
  | _ => Unit

structure Register where
  advanced : Bool := false
  counted : Bool := false
  corner : Bool := false
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Unit Register
abbrev Cfg := TM2.Cfg Alphabet Unit Register

def increment (m : Option Matching) (rest : Code) : Code :=
  .pop (.seed (testCount m .after)) (fun r _ => r)
    (.push (.seed (testCount m .before)) (fun _ => cast (by cases m <;> rfl) ()) rest)

def replaceCorner : Code :=
  .pop (.seed cornerSlot) (fun r _ => r) (.push (.seed cornerSlot) Register.corner .halt)

def countBanks : List (Option Matching) := [none, some (false,false), some (false,true), some (true,false), some (true,true)]

def updateCounts : Code := countBanks.foldr increment replaceCorner

def instructions : Unit → Code := fun _ =>
  .pop .remaining (fun _ x => { advanced := x.isSome })
    (.branch Register.advanced
      (.pop .untilCorner (fun r x => { r with counted := x.isSome })
        (.peek .untilCorner (fun r x => { r with corner := r.counted && x.isNone }) updateCounts))
      .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .remaining
  k₁ := .seed cornerSlot
  Γ := Alphabet
  Λ := Unit
  main := ()
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

def store (seed : TilingTilePayloadTM.Tapes) (remaining untilCorner : List Unit) : (k : Stack) → List (Alphabet k)
  | .seed k => seed k
  | .remaining => remaining
  | .untilCorner => untilCorner

def config (l : Option Unit) (r : Register) (seed : TilingTilePayloadTM.Tapes) (remaining untilCorner : Nat) : Cfg :=
  ⟨l, r, store seed (List.replicate remaining ()) (List.replicate untilCorner ())⟩

def origin {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool) : Cfg :=
  config (some ()) {} (TilingTilePayloadTM.start T tile words).stk (d-tile.val-1) (T.cornerTile.val-tile.val)

end NPOracle.GridTiling.TilingTileAdvanceTM
