import Theoretical.CCA2.Implementation.NativeCCAPhaseCircuit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Literal wire selectors for the two-stage enclosing NAND program.
The first source's inputs contain no challenge coordinates. The second
receives its original inputs, retained source state and complete challenge;
its trusted state comes from the first carry suffix with only context replaced.
-/
namespace NuSeal.NativeCCA.TwoStageWiring
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage

variable {p c ell t n s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t n s) (source1 : Second base ell t n s)

abbrev keyInput := p+(n+FiveDomainWiring.cipherWidth base ell t)
abbrev tape0 := 1+coins0 source0
abbrev tape1 := 1+coins1 source0 source1
abbrev rawWidth := keyInput base (n := n) (ell := ell) (t := t)+(tape0 base source0+tape1 base source0 source1)
abbrev state0 := FiveDomainWiring.stateWidth base ell t (count0 source0)
abbrev carry0 := (2+s)+state0 base source0
abbrev workWidth := rawWidth base source0 source1+carry0 base source0

def input (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t) : Bits (keyInput base (n := n) (ell := ell) (t := t)) :=
  Fin.append pub (Fin.append x (FrontendCodec.encodeCipher challenge))
def raw (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (coin0 : Bits (tape0 base source0)) (coin1 : Bits (tape1 base source0 source1)) : Bits (rawWidth base source0 source1) :=
  Fin.append (input base pub x challenge) (Fin.append coin0 coin1)

def pubIndex (i : Fin p) : Fin (rawWidth base source0 source1) :=
  (i.castAdd (n+FiveDomainWiring.cipherWidth base ell t)).castAdd (tape0 base source0+tape1 base source0 source1)
def inputIndex (i : Fin n) : Fin (rawWidth base source0 source1) :=
  ((i.castAdd (FiveDomainWiring.cipherWidth base ell t)).natAdd p).castAdd (tape0 base source0+tape1 base source0 source1)
def challengeIndex (i : Fin (FiveDomainWiring.cipherWidth base ell t)) : Fin (rawWidth base source0 source1) :=
  ((i.natAdd n).natAdd p).castAdd (tape0 base source0+tape1 base source0 source1)
def coin0Index (i : Fin (tape0 base source0)) : Fin (rawWidth base source0 source1) :=
  (i.castAdd (tape1 base source0 source1)).natAdd (keyInput base (n := n) (ell := ell) (t := t))
def coin1Index (i : Fin (tape1 base source0 source1)) : Fin (rawWidth base source0 source1) :=
  (i.natAdd (tape0 base source0)).natAdd (keyInput base (n := n) (ell := ell) (t := t))

def prepare0 : NandArithmetic.Circuit (rawWidth base source0 source1)
    ((n+FiveDomainWiring.stateWidth base ell t 0)+tape0 base source0) :=
  ((NandArithmetic.Circuit.select (inputIndex base source0 source1)).fanout
    ((PhaseCircuit.initial base ell t).relabel (Fin.addCases (pubIndex base source0 source1)
      (fun _ : Fin 1 => coin0Index base source0 source1 ((0 : Fin 1).castAdd (coins0 source0)))))).fanout
    (NandArithmetic.Circuit.select (coin0Index base source0 source1))

theorem prepare0_eval (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (coin0 : Bits (tape0 base source0)) (coin1 : Bits (tape1 base source0 source1)) :
    (prepare0 base source0 source1).eval (raw base source0 source1 pub x challenge coin0 coin1) =
      Fin.append (Fin.append x (SamplingModel.state (preContext base ell t pub) (SamplingLaw.emptyRows base ell t))) coin0 := by
  let r := raw base source0 source1 pub x challenge coin0 coin1
  have hi : r ∘ inputIndex base source0 source1 = x := by funext i; simp [r,raw,input,inputIndex]
  have hc : r ∘ coin0Index base source0 source1 = coin0 := by funext i; simp [r,raw,coin0Index]
  have hp : r ∘ Fin.addCases (pubIndex base source0 source1)
      (fun _ : Fin 1 => coin0Index base source0 source1 ((0 : Fin 1).castAdd (coins0 source0))) =
      Fin.append pub (fun _ : Fin 1 => coin0 ((0 : Fin 1).castAdd (coins0 source0))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [r,raw,input,pubIndex,coin0Index]
  rw [prepare0,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,hi,
    NandArithmetic.Circuit.eval_relabel,hp,PhaseCircuit.initial_eval,NandArithmetic.Circuit.eval_select,hc]

def oldStateIndex (i : Fin (state0 base source0)) : Fin (workWidth base source0 source1) :=
  (i.natAdd (2+s)).natAdd (rawWidth base source0 source1)
def retainedIndex (i : Fin s) : Fin (workWidth base source0 source1) :=
  ((i.natAdd 2).castAdd (state0 base source0)).natAdd (rawWidth base source0 source1)
def afterInputIndex : Fin (n+(s+FiveDomainWiring.cipherWidth base ell t)) → Fin (workWidth base source0 source1) :=
  Fin.addCases (fun i => (inputIndex base source0 source1 i).castAdd (carry0 base source0))
    (Fin.addCases (retainedIndex base source0 source1)
      (fun i => (challengeIndex base source0 source1 i).castAdd (carry0 base source0)))
def reframeIndex : Fin ((FiveDomainWiring.cipherWidth base ell t+state0 base source0)+1) → Fin (workWidth base source0 source1) :=
  Fin.addCases (Fin.addCases
    (fun i => (challengeIndex base source0 source1 i).castAdd (carry0 base source0)) (oldStateIndex base source0 source1))
    (fun _ : Fin 1 => (coin1Index base source0 source1 ((0 : Fin 1).castAdd (coins1 source0 source1))).castAdd (carry0 base source0))

def prepare1 : NandArithmetic.Circuit (workWidth base source0 source1)
    (((n+(s+FiveDomainWiring.cipherWidth base ell t))+state0 base source0)+tape1 base source0 source1) :=
  ((NandArithmetic.Circuit.select (afterInputIndex base source0 source1)).fanout
    ((PhaseCircuit.reframe base ell t (count0 source0)).relabel (reframeIndex base source0 source1))).fanout
      (NandArithmetic.Circuit.select (fun i => (coin1Index base source0 source1 i).castAdd (carry0 base source0)))

theorem prepare1_eval (pub : Bits p) (x : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (coin0 : Bits (tape0 base source0)) (coin1 : Bits (tape1 base source0 source1)) (chosen : Bits (2+s)) (old : Bits (state0 base source0)) :
    (prepare1 base source0 source1).eval
      (Fin.append (raw base source0 source1 pub x challenge coin0 coin1) (Fin.append chosen old)) =
      Fin.append (Fin.append (Frontend.secondInput x (Frontend.readFirst chosen).2 challenge)
        (PhaseCircuit.replace base (FrontendCodec.encodeCipher challenge) old)) coin1 := by
  let w := Fin.append (raw base source0 source1 pub x challenge coin0 coin1) (Fin.append chosen old)
  have hi : w ∘ afterInputIndex base source0 source1 = Frontend.secondInput x (Frontend.readFirst chosen).2 challenge := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [w,raw,input,afterInputIndex,inputIndex,Frontend.secondInput]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
        simp [w,raw,input,afterInputIndex,retainedIndex,challengeIndex,Frontend.secondInput,Frontend.readFirst]
  have hr : w ∘ reframeIndex base source0 source1 =
      Fin.append (Fin.append (FrontendCodec.encodeCipher challenge) old)
        (fun _ : Fin 1 => coin1 ((0 : Fin 1).castAdd (coins1 source0 source1))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
        simp [w,raw,input,reframeIndex,challengeIndex,oldStateIndex]
    · simp [w,raw,reframeIndex,coin1Index]
  have hc : w ∘ (fun i => (coin1Index base source0 source1 i).castAdd (carry0 base source0)) = coin1 := by
    funext i
    simp [w,raw,coin1Index]
  rw [prepare1,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,hi,
    NandArithmetic.Circuit.eval_relabel,hr,PhaseCircuit.reframe_eval,NandArithmetic.Circuit.eval_select,hc]

theorem prepare0_gates : (prepare0 base source0 source1).gates = 3 := by simp [prepare0,PhaseCircuit.initial_gates]
theorem prepare1_gates : (prepare1 base source0 source1).gates = 2 := by simp [prepare1,PhaseCircuit.reframe_gates]

end NuSeal.NativeCCA.TwoStageWiring
