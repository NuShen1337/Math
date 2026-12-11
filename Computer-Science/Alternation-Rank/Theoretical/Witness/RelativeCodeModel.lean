import Theoretical.Witness.RelativeTrialModel
import Theoretical.Machines.Core.ClockedVerifierModel
import Mathlib.Tactic.DeriveEncodable

namespace NPOracle.OracleDiagonal.Relative

/-- A register program has a finite instruction table. Each assignment
concatenates a fixed list of words, and the clock caps register lengths.
Register zero initially holds the input. On the outer machine the next
register holds the random tape. -/
inductive Arg where
  | reg (i : Nat)
  | lit (w : Word)
  | tail (i : Nat)
  | ones (i : Nat)
  | reply
  deriving Encodable

abbrev Expr := List Arg
abbrev Bank := List Word

def read (xs : Bank) (i : Nat) : Word := xs[i]?.getD []

def Arg.eval (xs : Bank) (bits : Word) : Arg → Word
  | .reg i => read xs i
  | .lit w => w
  | .tail i => (read xs i).tail
  | .ones i => List.replicate (read xs i).length true
  | .reply => bits

def value (xs : Bank) (bits : Word) (e : Expr) := e.flatMap (Arg.eval xs bits)

structure Jump where
  pc : Nat
  args : List Expr
  deriving Encodable

inductive Instr where
  | halt (e : Expr)
  | go (j : Jump)
  | empty (i yes no : Nat)
  | branch (e : Expr) (yes no : Nat)
  | test (e : Expr) (yes no : Nat)
  | guess (yes no : Jump)
  | queue (e : Expr) (pc : Nat)
  | submit (j : Jump)
  deriving Encodable

abbrev Code := List Instr

structure State where
  pc : Nat
  regs : Bank

def fetch (P : Code) (c : State) := P[c.pc]?.getD (.halt [])

def Jump.enter (j : Jump) (s : Nat) (xs : Bank) (bits : Word) : State :=
  ⟨j.pc,j.args.map (fun e => (value xs bits e).take s)⟩

def verifierStep (P : Code) (s : Nat) (c : State) : ClockedVerifier.Action State :=
  let xs := c.regs
  match fetch P c with
  | .halt e => .halt ((value xs [] e).headD false)
  | .go j => .continueAt (j.enter s xs [])
  | .empty i u v => .continueAt ⟨if (read xs i).isEmpty then u else v,xs⟩
  | .branch e u v => .continueAt ⟨if (value xs [] e).headD false then u else v,xs⟩
  | .test e u v => .ask (value xs [] e) ⟨u,xs⟩ ⟨v,xs⟩
  | .guess y n => .choose (y.enter s xs []) (n.enter s xs [])
  | .queue .. | .submit .. => .halt false

structure Verifier where
  code : Code
  clock : Polynomial Nat

def Verifier.query (V : Verifier) (w : Word) : LayerQuery :=
  let s := V.clock.eval w.length
  ClockedVerifier.query (verifierStep V.code s) s s ⟨0,[w]⟩

structure Outer where
  cpu : State
  pending : List Word

/-- A query is enqueued without observing its answer. Only submit
releases a vector of answers and clears the queue. Direct membership
can affect control flow both before and after submission. -/
def outerStep (P : Code) (V : Verifier) (s : Nat) (c : Outer) : Action Outer :=
  let xs := c.cpu.regs
  let ws := c.pending
  match fetch P c.cpu with
  | .halt e => .halt ((value xs [] e).headD false)
  | .go j => .next ⟨j.enter s xs [],ws⟩
  | .empty i u v => .next ⟨⟨if (read xs i).isEmpty then u else v,xs⟩,ws⟩
  | .branch e u v => .next ⟨⟨if (value xs [] e).headD false then u else v,xs⟩,ws⟩
  | .test e u v => .direct (value xs [] e) (fun b => ⟨⟨if b then u else v,xs⟩,ws⟩)
  | .guess .. => .halt false
  | .queue e pc => .next ⟨⟨pc,xs⟩,ws ++ [(value xs [] e).take s]⟩
  | .submit j => .send (ws.map V.query) (fun bits => ⟨j.enter s xs bits,[]⟩)

structure Machine where
  code : Code
  verifier : Verifier
  clock : Polynomial Nat
  coins : Polynomial Nat

namespace Machine

/-- The extra component keeps the initial clock fixed as registers change. -/
def trial (M : Machine) : Trial where
  C := Nat × Outer
  step := fun (s,c) => match outerStep M.code M.verifier s c with
    | .halt b => .halt b
    | .next d => .next (s,d)
    | .direct w k => .direct w (fun b => (s,k b))
    | .send qs k => .send qs (fun bits => (s,k bits))
  clock := M.clock
  coins := M.coins
  start := fun w t => (M.clock.eval w.length,⟨⟨0,[w,t]⟩,[]⟩)

noncomputable def deterministic (M : Machine) (O : Oracle) (w : Word) : Bool :=
  let s := M.clock.eval w.length
  run (outerStep M.code M.verifier s) s O s s ⟨⟨0,[w,[]]⟩,[]⟩

end Machine

def onlyVerifier (P : Code) : Bool :=
  P.all fun i => match i with
    | .test .. | .guess .. => false
    | _ => true

def InAdaptive (O : Oracle) (L : Word → Bool) :=
  ∃ M : Machine, onlyVerifier M.code = true ∧ ∀ w, M.deterministic O w = L w

def InSingleBatch (O : Oracle) (L : Word → Bool) :=
  ∃ M : Machine, ∀ w : Word, (2/3 : ℝ) ≤ ∑ t : M.trial.Tape w.length, uniformPrior _ t *
    (indicator (M.trial.output O w t = L w) 1 : Nat)

noncomputable def language (O : Oracle) (w : Word) := orderedLayerLabel w.length O

end NPOracle.OracleDiagonal.Relative
