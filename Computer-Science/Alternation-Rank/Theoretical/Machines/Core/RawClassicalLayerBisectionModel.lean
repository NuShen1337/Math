import Theoretical.Witness.ClassicalLayerBisectionModel

namespace NPOracle.OracleDiagonal.RawClassicalLayerBisection

open Turing

inductive Label where
  | scan | search (label : RankBisectionTM.Label)
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt RankBisectionTM.Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg RankBisectionTM.Alphabet Label (Option Bool)

def lift : RankBisectionTM.Code → Code
  | .push k f s => .push k f (lift s)
  | .pop k f s => .pop k f (lift s)
  | .peek k f s => .peek k f (lift s)
  | .load f s => .load f (lift s)
  | .branch f y n => .branch f (lift y) (lift n)
  | .goto f => .goto (Label.search ∘ f)
  | .halt => .halt

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def instructions : Label → Code
  | .scan => .pop .query (fun _ next => next)
    (.branch Option.isSome
      (.branch (fun b => b.getD false)
        (.push (.source .pending) (fun _ => false)
          (.push (.source .header) (fun _ => true) (jump .scan)))
        (.load (fun _ => none) .halt))
      (.push (.source .header) (fun _ => false) (jump (.search .beginRound))))
  | .search l => lift (RankBisectionTM.instructions l)

def machine : FinTM2 where
  K := RankBisectionTM.Stack
  k₀ := .query
  k₁ := .output
  Γ := RankBisectionTM.Alphabet
  Λ := Label
  main := .scan
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

/-- Every query carries the unary layer tag and its binary threshold.
The reply rule is independent of the original input to the outer machine. -/
noncomputable def answer (O : Oracle) (word : Word) : Bool :=
  match ThresholdEncoding.readUnary word with
  | none => false
  | some (q, bits) => ClassicalLayerBisection.answer q O bits

noncomputable def step (O : Oracle) (c : Cfg) : Option Cfg :=
  match c.l with
  | some (.search .ask) => some ⟨some (.search .drain), none,
      Function.update c.stk (.source .selected) (answer O (c.stk .query) :: c.stk (.source .selected))⟩
  | _ => machine.step c

def clock (q : Nat) : Nat := q + 1 + RankBisectionTM.timeBound (ThresholdEncoding.unary q) [] q

noncomputable def language (O : Oracle) (input : Word) : Bool :=
  if input.all id then orderedLayerLabel input.length O else false

end NPOracle.OracleDiagonal.RawClassicalLayerBisection
