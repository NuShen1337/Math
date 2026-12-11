import Theoretical.Machines.Core.IndexedGeneratorModel

namespace NPOracle.IteratedGenerator

open Turing StateTransition Polynomial SATQueryCertificate

noncomputable section

variable (G : Generator)

/-- Parse a unary iteration count. An unterminated header has empty payload. -/
def split : List Bool → Nat × List Bool
  | [] => (0, [])
  | false :: w => (0, w)
  | true :: w => ((split w).1 + 1, (split w).2)

inductive Aux where
  | source | counter | scratch | result
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.source, .counter, .scratch, .result]
  (by intro a; cases a <;> simp)

inductive Control where
  | count | reverse | next | restore | drain | finish
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.count, .reverse, .next, .restore, .drain, .finish]
  (by intro c; cases c <;> simp)

abbrev Stack := G.machine.K ⊕ Aux
instance : DecidableEq (Stack G) :=
  letI := G.machine.kDecidableEq
  inferInstanceAs (DecidableEq (G.machine.K ⊕ Aux))

abbrev Label := Control ⊕ G.machine.Λ
abbrev Reg := G.machine.σ ⊕ Option Bool

abbrev Alphabet : Stack G → Type
  | .inl k => G.machine.Γ k
  | .inr _ => Bool

abbrev Cfg := TM2.Cfg (Alphabet G) (Label G) (Reg G)
abbrev Code := TM2.Stmt (Alphabet G) (Label G) (Reg G)
abbrev Tapes := (k : Stack G) → List (Alphabet G k)
abbrev Work := (k : G.machine.K) → List (G.machine.Γ k)

def saved : Reg G → Option Bool := Sum.elim (fun _ => none) id

def workPhase : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ (Alphabet G) (Label G) (Reg G) where
  slot := .inl
  alphabet _ := rfl
  label := .inr
  load := Sum.elim id (fun _ => G.machine.initialState)
  save := .inl
  stop := .inl .drain

def jump (l : Control) : Code G := .load (fun _ => .inr none) (.goto fun _ => .inl l)
def bit (r : Reg G) := (saved G r).getD false
def present (r : Reg G) := (saved G r).isSome

/-- The work bank belongs to a single call. We keep the result in reverse
order between successive calls, so both transfers cost one step per bit. -/
def control : Control → Code G
  | .count => .pop (.inr .source) (fun _ v => .inr v) (.branch (bit G)
      (.push (.inr .counter) (fun _ => true) (jump G .count)) (jump G .reverse))
  | .reverse => .pop (.inr .source) (fun _ b => .inr b) (.branch (present G)
      (.push (.inr .scratch) (bit G) (jump G .reverse)) (jump G .next))
  | .next => .pop (.inr .counter) (fun _ v => .inr v)
      (.branch (present G) (jump G .restore) (jump G .finish))
  | .restore => .pop (.inr .scratch) (fun _ b => .inr b) (.branch (present G)
      (.push (.inl G.machine.k₀) (fun r => cast G.inputBool.symm (bit G r)) (jump G .restore))
      (.load (fun _ => .inl G.machine.initialState) (.goto fun _ => .inr G.machine.main)))
  | .drain => .pop (.inl G.machine.k₁) (fun _ b => .inr (b.map (cast G.outputBool)))
      (.branch (present G) (.push (.inr .scratch) (bit G) (jump G .drain)) (jump G .next))
  | .finish => .pop (.inr .scratch) (fun _ b => .inr b) (.branch (present G)
      (.push (.inr .result) (bit G) (jump G .finish)) (.load (fun _ => .inr none) .halt))

def instructions : Label G → Code G
  | .inl c => control G c
  | .inr l => StackPhaseLink.code (workPhase G) (G.machine.m l)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : FinTM2 where
  K := Stack G
  Γ := Alphabet G
  Λ := Label G
  σ := Reg G
  k₀ := .inr .source
  k₁ := .inr .result
  main := .inl .count
  initialState := .inr none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions G

def perCall := 2 * X + 3 + G.clock
def clock := 3 * X + 4 + X * perCall G

end

end NPOracle.IteratedGenerator
