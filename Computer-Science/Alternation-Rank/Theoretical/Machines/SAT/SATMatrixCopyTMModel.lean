import Theoretical.Hierarchy.Advice.AdaptiveSATMatrixTMModel

namespace NPOracle.SATMatrixCopyTM

open Turing SATQueryCertificate AdaptiveSATBlocks

noncomputable section

inductive Field where
  | word | coins | answers | coinWidth | calls | copies
  deriving DecidableEq

def fields : List Field := [.word,.coins,.answers,.coinWidth,.calls,.copies]
instance : Fintype Field := Fintype.ofList fields (by intro k; cases k <;> simp [fields])

abbrev Cell : Field → Type
  | .word | .coins | .answers => Bool
  | _ => Unit

instance : ∀ k, Inhabited (Cell k)
  | .word | .coins | .answers => ⟨false⟩
  | .coinWidth | .calls | .copies => ⟨()⟩

instance : ∀ k, Fintype (Cell k)
  | .word | .coins | .answers => inferInstanceAs (Fintype Bool)
  | .coinWidth | .calls | .copies => inferInstanceAs (Fintype Unit)

abbrev Core (G R : Generator) := AdaptiveSATMatrixTM.machine G R
abbrev Stack (G R : Generator) := (Core G R).K ⊕ (Field ⊕ Unit)
abbrev Label (G R : Generator) := (Bool × StackSnapshotTM.Label fields) ⊕ ((Core G R).Λ ⊕ Option Bool)
abbrev Register (G R : Generator) := StackSnapshotTM.Register Cell ⊕ (Core G R).σ

instance (G R : Generator) : DecidableEq (Stack G R) :=
  letI : DecidableEq (Core G R).K := (Core G R).kDecidableEq
  inferInstanceAs (DecidableEq ((Core G R).K ⊕ (Field ⊕ Unit)))

abbrev Alphabet (G R : Generator) : Stack G R → Type
  | .inl k => (Core G R).Γ k
  | .inr (.inl k) => Cell k
  | .inr (.inr _) => Unit

abbrev Cfg (G R : Generator) := TM2.Cfg (Alphabet G R) (Label G R) (Register G R)
abbrev Code (G R : Generator) := TM2.Stmt (Alphabet G R) (Label G R) (Register G R)
abbrev Tapes (G R : Generator) := ∀ k : Stack G R, List (Alphabet G R k)
abbrev answerTape (G R : Generator) : Stack G R := .inl (Core G R).k₁

def reportSlot (R : Generator) : Field → SATReportTM.Stack R
  | .word => .inr (.inl .word)
  | .coins => .inr (.inl .coins)
  | .answers => .inr (.inl .answers)
  | .coinWidth => .inr (.inl .coinWidth)
  | .calls => .inr (.inl .calls)
  | .copies => SATReportTM.copiesTape R

def scanSlot (G : Generator) : Field → SATClaimScanTM.Stack G
  | .word => .inl (.inr (false,false))
  | .coins => .inr .coins
  | .answers => .inr .answers
  | .coinWidth => .inr .coinWidth
  | .calls => .inr .answerWidth
  | .copies => .inr .copies

def refuteSlot (G R : Generator) : Field → Stack G R
  | .word => .inl (.inr (.inl (.inl (SATClaimStepTM.wordTape G))))
  | .coins => .inl (.inr (.inl (.inr (.inl .coins))))
  | .answers => .inl (.inr (.inl (.inr (.inl .answers))))
  | .coinWidth => .inl (.inr (.inl (.inr (.inl .coinWidth))))
  | .calls => .inl (.inr (.inl (.inr (.inl .calls))))
  | .copies => .inr (.inr ())

def slot (G R : Generator) (second : Bool) : StackSnapshotTM.Stack Field → Stack G R
  | .source k => .inl (.inl (.inl (reportSlot R k)))
  | .scratch k => .inr (.inl k)
  | .target k => if second then refuteSlot G R k else .inl (.inl (.inr (.inl (scanSlot G k))))

def copyPhase (G R : Generator) (second : Bool) : StackPhaseLink.Phase (StackSnapshotTM.Alphabet Cell)
    (StackSnapshotTM.Label fields) (StackSnapshotTM.Register Cell) (Alphabet G R) (Label G R) (Register G R) where
  slot := slot G R second
  alphabet k := by
    cases k with
    | source k => cases k <;> rfl
    | scratch _ => rfl
    | target k => cases second <;> cases k <;> first | rfl | exact G.inputBool.symm
  load := Sum.elim id (fun _ => none)
  save := .inl
  label l := .inl (second,l)
  stop := .inr (.inr (some second))

def corePhase (G R : Generator) : StackPhaseLink.Phase (Core G R).Γ (Core G R).Λ (Core G R).σ
    (Alphabet G R) (Label G R) (Register G R) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim (fun _ => (Core G R).initialState) id
  save := .inr
  label l := .inr (.inl l)
  stop := .inr (.inr none)

def instructions (G R : Generator) : Label G R → Code G R
  | .inl (second,l) => StackPhaseLink.code (copyPhase G R second) (StackSnapshotTM.instructions fields l)
  | .inr (.inl l) => StackPhaseLink.code (corePhase G R) ((Core G R).m l)
  | .inr (.inr (some false)) => .load (fun _ => .inl none) (.goto fun _ => .inl (true,0,false))
  | .inr (.inr (some true)) => .load (fun _ => .inr (Core G R).initialState)
      (.goto fun _ => .inr (.inl (Core G R).main))
  | .inr (.inr none) => .load (fun _ => .inl none) .halt

def machine (G R : Generator) : FinTM2 :=
  letI : Fintype (Core G R).K := (Core G R).kFin
  letI : Fintype (Core G R).Λ := (Core G R).ΛFin
  letI : Fintype (Core G R).σ := (Core G R).σFin
  { K := Stack G R, Γ := Alphabet G R, Λ := Label G R, σ := Register G R,
    k₀ := (copyPhase G R false).slot (.source .word), k₁ := answerTape G R,
    main := .inl (false,0,false), initialState := .inl none,
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := instructions G R }

structure Input where
  word : List Bool
  coins : List Bool
  answers : List Bool
  coinWidth : Nat
  calls : Nat
  copies : Nat

def empty : Input := ⟨[], [], [], 0, 0, 0⟩
def raw (x : Input) : StackSnapshotTM.Bank Cell
  | .word => x.word
  | .coins => x.coins
  | .answers => x.answers
  | .coinWidth => List.replicate x.coinWidth ()
  | .calls => List.replicate x.calls ()
  | .copies => List.replicate x.copies ()

def board (G R : Generator) (a b c : Input) (yes mask witness : List Bool) (width : Nat) : Tapes G R
  | .inl (.inl (.inl k)) => (SATReportTM.start R a.word a.coins a.answers a.coinWidth a.calls a.copies).stk k
  | .inl (.inl (.inr (.inl k))) =>
      (SATClaimScanTM.start G b.word b.coins b.answers yes b.copies b.coinWidth b.calls width).stk k
  | .inl (.inr (.inl k)) => (SATRefuteTM.start G c.word c.coins c.answers mask witness c.coinWidth c.calls).stk k
  | .inr (.inr _) => List.replicate c.copies ()
  | _ => []

/-- One copy of each input field. The two secondary work areas have
only their private inputs, namely the witness table, mask and candidate. -/
def start (G R : Generator) (s : Layout) (word coins answers yes mask witness : List Bool) : Cfg G R :=
  let x : Input := ⟨word, coins, answers, s.coins, s.calls, s.copies⟩
  ⟨some (.inl (false,0,false)), .inl none, board G R x empty empty yes mask witness s.witness⟩

def size (x : Input) :=
  x.word.length + x.coins.length + x.answers.length + x.coinWidth + x.calls + x.copies

open Polynomial in
def timeBound (G R : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let copies := C 2 * (coins + C 100)
  let cap := X + copies * coins + copies * calls + coins + calls + copies
  C 24 * (cap + C 1) + C 5 + AdaptiveSATMatrixTM.matrixTime G R coins calls

end

end NPOracle.SATMatrixCopyTM
