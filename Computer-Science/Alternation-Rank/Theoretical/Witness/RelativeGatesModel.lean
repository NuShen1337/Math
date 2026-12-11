import Theoretical.Witness.RelativeCoherentModel
import Theoretical.Witness.UniformQuantumCircuitModel

namespace NPOracle.OracleDiagonal.Relative.Coherent

open QuantumOracleCircuit QuantumQuery.GateCircuit

open QuantumQuery
open UniformQuantumCircuit (readOrder readGate WireCode)

/-- A gate generator has no oracle. Its branch instruction branches on
the first bit of an expression. A timeout produces an empty record. -/
def execute (P : Code) (s : Nat) : Nat → Relative.State → Bank
  | 0, _ => []
  | t+1, c =>
    match fetch P c with
    | .halt _ => c.regs
    | .go j => execute P s t (j.enter s c.regs [])
    | .empty i y n => execute P s t ⟨if (read c.regs i).isEmpty then y else n,c.regs⟩
    | .branch e y n => execute P s t ⟨if (value c.regs [] e).headD false then y else n,c.regs⟩
    | _ => []

structure Generator where
  program : Code
  degree : Nat
  verifier : Verifier

namespace Generator

variable (M : Generator) (w : Word)

def size := (w.length + 2) ^ M.degree

abbrev Index := Fin (M.size w + 1) × Fin (M.size w + 1) × Fin (M.size w + 1)

def table (idx : M.Index w) : Bank :=
  let u := fun n => List.replicate n true
  execute M.program (M.size w) (M.size w)
    ⟨0,[w,u idx.1.val,u idx.2.1.val,u idx.2.2.val]⟩

/-- The zero row describes initialization. Positive rows describe
oracle stages. Column zero gives the layout, later columns give gates.
Positive offsets enumerate swaps for the wire permutation. -/
def record (i j k : Nat) : Bank :=
  if h : i ≤ M.size w ∧ j ≤ M.size w ∧ k ≤ M.size w then
    M.table w (⟨i,Nat.lt_succ_of_le h.1⟩,⟨j,Nat.lt_succ_of_le h.2.1⟩,⟨k,Nat.lt_succ_of_le h.2.2⟩)
  else []

def initial := (read (M.record w 0 0 0) 0).take (M.size w)

def enabled (xs : Bank) := (read xs 0).headD false

def field (xs : Bank) (i : Nat) := min (read xs i).length (M.size w)

def swaps (i j : Nat) : WireCode :=
  (List.range (M.size w)).filterMap fun k =>
    let data := M.record w i j (k+1)
    if enabled data then some (M.field w data 1,M.field w data 2) else none

variable {G : Type} [Encodable G] (lib : Library G)

def gates (n i : Nat) : List (Call lib n) :=
  (List.range (M.size w)).filterMap fun j =>
    let data := M.record w i (j+1) 0
    if enabled data then
      readGate lib n (M.field w data 1,M.swaps w i (j+1))
    else none

def block (n i : Nat) : Option (Stage lib Unit n) :=
  let data := M.record w i 0 0
  let width := M.field w data 1
  let bits := M.field w data 2
  if h : enabled data ∧ width*bits+width ≤ n then do
    let order ← readOrder n (M.swaps w i 0)
    let kind := if (read data 3).headD false then QueryKind.verifier () else .direct
    pure ⟨⟨width,bits,h.2,order⟩,kind,M.gates w lib n i⟩
  else none

def circuit : Program lib Unit (M.initial w).length :=
  let n := (M.initial w).length
  let out := M.field w (M.record w 0 0 0) 1
  ⟨(M.initial w).get,M.gates w lib n 0,
    (List.range (M.size w)).filterMap (fun i => M.block w lib n (i+1)),
    if h : out < n then some ⟨out,h⟩ else none⟩

noncomputable def success (O : Oracle) (b : Bool) : ℝ :=
  let p := M.circuit w lib
  eventProbability (fun bits => p.read bits = b)
    (p.state (library M.verifier) p.stages.length O)

def OneBatch := ∀ x : Word, (M.circuit x lib).paidRounds ≤ 1

def FewBatches := ∀ δ : ℝ, 0 < δ → ∃ N : Nat, ∀ x : Word, N ≤ x.length →
  ((M.circuit x lib).paidRounds : ℝ) * Real.log ((x.length : ℝ) + 1) ≤ δ * (x.length : ℝ)

end Generator

variable {G : Type} [Encodable G] (lib : Library G)

def InBQP (restriction : Generator → Prop) (O : Oracle) (L : Word → Bool) :=
  ∃ M : Generator, restriction M ∧ ∀ w : Word, (2/3 : ℝ) ≤ M.success w lib O (L w)

end NPOracle.OracleDiagonal.Relative.Coherent
