import Theoretical.Transfer.Encoded.EncodedINDPostprocess
import Theoretical.Transfer.Classical.ClassicalOracleBackendResources

/-! The classical two-stage adapter is an actual fair-tape NAND circuit. Its
first stage returns the two message bits and its complete bounded classical
private state. The second stage receives that same sampled state once. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDClassical
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedINDTwoStage

structure Adversary (p k s : Nat) where
  first : ClassicalOracleBackend.Primitive p (2+s)
  second : ClassicalOracleBackend.Primitive ((p+s)+k) 1

namespace Adversary
variable {p k s : Nat} (A : Adversary p k s)

def secondInput (_A : Adversary p k s) (pub : Bits p) (state : Bits (2+s)) (cipher : Bits k) : Bits ((p+s)+k) :=
  Fin.append (Fin.append pub (fun i => state (i.natAdd 2))) cipher

abbrev coins := A.first.coins+(A.second.coins+1)
abbrev rawWidth := (p+k)+A.coins
abbrev firstWidth := A.rawWidth+(2+s)

def publicWire : Fin p → Fin A.rawWidth := fun i => (i.castAdd k).castAdd A.coins
def cipherWire : Fin k → Fin A.rawWidth := fun i => (i.natAdd p).castAdd A.coins
def firstTapeWire : Fin A.first.coins → Fin A.rawWidth :=
  fun i => (i.castAdd (A.second.coins+1)).natAdd (p+k)
def secondTapeWire : Fin A.second.coins → Fin A.rawWidth :=
  fun i => ((i.castAdd 1).natAdd A.first.coins).natAdd (p+k)
def fairWire : Fin A.rawWidth :=
  (((0 : Fin 1).natAdd A.second.coins).natAdd A.first.coins).natAdd (p+k)

def firstArgs : Fin (p+A.first.coins) → Fin A.rawWidth :=
  Fin.append A.publicWire A.firstTapeWire

def firstCircuit : NandArithmetic.Circuit A.rawWidth A.firstWidth :=
  (NandArithmetic.Circuit.select id).fanout (A.first.circuit.relabel A.firstArgs)

def secondArgs : Fin (((p+s)+k)+A.second.coins) → Fin A.firstWidth :=
  Fin.append
    (Fin.append
      (Fin.append (fun i => (A.publicWire i).castAdd (2+s))
        (fun i => (i.natAdd 2).natAdd A.rawWidth))
      (fun i => (A.cipherWire i).castAdd (2+s)))
    (fun i => (A.secondTapeWire i).castAdd (2+s))

def secondCircuit : NandArithmetic.Circuit A.firstWidth (A.firstWidth+1) :=
  (NandArithmetic.Circuit.select id).fanout (A.second.circuit.relabel A.secondArgs)

def postArgs : Fin 4 → Fin (A.firstWidth+1) :=
  ![((0 : Fin (2+s)).natAdd A.rawWidth).castAdd 1,
    ((1 : Fin (2+s)).natAdd A.rawWidth).castAdd 1,
    (0 : Fin 1).natAdd A.firstWidth,
    (A.fairWire.castAdd (2+s)).castAdd 1]

def fresh : ClassicalOracleBackend.Primitive (p+k) 1 where
  coins := A.coins
  circuit := (A.firstCircuit.comp A.secondCircuit).comp (postCircuit.relabel A.postArgs)

theorem fresh_gates : A.fresh.circuit.gates =
    A.first.circuit.gates+A.second.circuit.gates+postCircuit.gates := by
  simp [fresh, firstCircuit, secondCircuit]

theorem firstArgs_read (pub : Bits p) (cipher : Bits k)
    (t1 : Bits A.first.coins) (t2 : Bits A.second.coins) (fair : Bits 1) :
    (Fin.append (Fin.append pub cipher) (Fin.append t1 (Fin.append t2 fair))) ∘ A.firstArgs =
      Fin.append pub t1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [firstArgs, publicWire, firstTapeWire,
      Fin.append_left, Fin.append_right]

theorem secondArgs_read (pub : Bits p) (cipher : Bits k) (state : Bits (2+s))
    (t1 : Bits A.first.coins) (t2 : Bits A.second.coins) (fair : Bits 1) :
    Fin.append (Fin.append (Fin.append pub cipher) (Fin.append t1 (Fin.append t2 fair))) state ∘
      A.secondArgs = Fin.append (A.secondInput pub state cipher) t2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [secondArgs, secondInput, publicWire,
          Fin.append_left, Fin.append_right]
    · simp [secondArgs, secondInput, cipherWire,
        Fin.append_left, Fin.append_right]
  · simp [secondArgs, secondTapeWire,
      Fin.append_left, Fin.append_right]

theorem postArgs_read (pub : Bits p) (cipher : Bits k) (state : Bits (2+s))
    (guess : Bits 1) (t1 : Bits A.first.coins) (t2 : Bits A.second.coins) (fair : Bits 1) :
    Fin.append
      (Fin.append (Fin.append (Fin.append pub cipher) (Fin.append t1 (Fin.append t2 fair))) state)
      guess ∘ A.postArgs = ![state 0,state 1,guess 0,fair 0] := by
  funext i
  fin_cases i <;> simp [postArgs, fairWire, Fin.append_left,
    Fin.append_right]

/-- Pointwise execution, before any probability reasoning. Exactly one raw
tape for each stage and one additional fair bit are statically allocated. -/
theorem fresh_run (pub : Bits p) (cipher : Bits k)
    (t1 : Bits A.first.coins) (t2 : Bits A.second.coins) (fair : Bits 1) :
    A.fresh.run (Fin.append pub cipher) (Fin.append t1 (Fin.append t2 fair)) =
      fun _ => outputBit (EncodedINDTwoStage.Adversary.triple
        (A.first.run pub t1 0) (A.first.run pub t1 1)
        (A.second.run (A.secondInput pub (A.first.run pub t1) cipher) t2 0)) (fair 0) := by
  simp only [ClassicalOracleBackend.Primitive.run, fresh,
    NandArithmetic.Circuit.eval_comp, firstCircuit, secondCircuit,
    NandArithmetic.Circuit.eval_fanout, NandArithmetic.Circuit.eval_select,
    NandArithmetic.Circuit.eval_relabel, Function.comp_id]
  rw [firstArgs_read, secondArgs_read, postArgs_read]
  funext i
  have hx : ![A.first.run pub t1 0,A.first.run pub t1 1,
      A.second.run (A.secondInput pub (A.first.run pub t1) cipher) t2 0,fair 0] =
      Fin.append (EncodedINDTwoStage.Adversary.triple (A.first.run pub t1 0)
        (A.first.run pub t1 1)
        (A.second.run (A.secondInput pub (A.first.run pub t1) cipher) t2 0))
        (fun _ : Fin 1 => fair 0) := by
    funext j; fin_cases j <;> rfl
  simp only [ClassicalOracleBackend.Primitive.run] at hx
  rw [hx]
  exact postCircuit_eval _ _ i

end Adversary
end NuSeal.EncodedINDClassical
