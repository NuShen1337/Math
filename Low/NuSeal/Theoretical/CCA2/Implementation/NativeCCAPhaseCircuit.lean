import Theoretical.CCA2.Sampling.NativeCCASamplingDeterministic

set_option backward.isDefEq.respectTransparency false

/-! Actual NAND initialization and phase/challenge replacement. Initial
private state contains only zero context and the retained public description.
The boundary copies every old public/cache bit and replaces only context.
-/
namespace NuSeal.NativeCCA.PhaseCircuit
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring SamplingModel SamplingLaw

def initialIndex {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    Fin (FiveDomainWiring.stateWidth base ell t 0) → Fin (p+1) :=
  Fin.addCases (fun _ : Fin (FiveDomainWiring.contextWidth base ell t) => Fin.last p)
    (fun i => (Fin.cast (by simp [PublicOracleWiring.stateWidth]) i).castAdd 1)

def initial {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    NandArithmetic.Circuit (p+1) (FiveDomainWiring.stateWidth base ell t 0) :=
  ((NandArithmetic.Circuit.select (Fin.castAdd 1)).fanout
    ((Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd p))).mapOutput (initialIndex base ell t)

theorem zero_context {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    FiveDomainWiring.context base false (TableLogic.decodeCipher (fun _ : Fin (TableLogic.cipherWidth (ell*c) t) => false)) =
      fun _ => false := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [FiveDomainWiring.context,TableLogic.encode_decode]

theorem initial_eval {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) (pub : Bits p) (seed : Bits 1) :
    (initial base ell t).eval (Fin.append pub seed) = state (SamplingTwoStage.preContext base ell t pub) (emptyRows base ell t) := by
  have hp : Fin.append pub seed ∘ Fin.castAdd 1 = pub := by funext i; simp
  have hz : ((Gates.constant false).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd p)).eval (Fin.append pub seed) =
      fun _ : Fin 1 => false := by funext i; simp
  rw [initial,NandArithmetic.Circuit.eval_mapOutput,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,hp,hz]
  simp only [state,SamplingTwoStage.preContext,FiveDomainWiring.state,zero_context]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [initialIndex,Function.comp_apply,Fin.addCases_left,Fin.append_left]
    change Fin.append pub (fun _ : Fin 1 => false) ((0 : Fin 1).natAdd p) = false
    rw [Fin.append_right]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [initialIndex,Function.comp_apply,Fin.addCases_right,Fin.append_right,Fin.append_left]
      congr 1
    · exact Fin.elim0 ⟨k.val,by simpa using k.isLt⟩

theorem initial_gates {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : (initial base ell t).gates = 3 := by
  simp [initial,Gates.constantCost]

def replace {p c ell t q : Nat} (base : Primitive (p+1) c)
    (challenge : Bits (FiveDomainWiring.cipherWidth base ell t)) (old : Bits (FiveDomainWiring.stateWidth base ell t q)) :
    Bits (FiveDomainWiring.stateWidth base ell t q) :=
  Fin.append (Fin.append (fun _ : Fin 1 => true) challenge)
    (fun i => old (i.natAdd (FiveDomainWiring.contextWidth base ell t)))

def replaceIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Fin (FiveDomainWiring.stateWidth base ell t q) →
      Fin (1+(FiveDomainWiring.cipherWidth base ell t+FiveDomainWiring.stateWidth base ell t q)) :=
  Fin.addCases
    (Fin.addCases (fun _ : Fin 1 => (0 : Fin 1).castAdd (FiveDomainWiring.cipherWidth base ell t+FiveDomainWiring.stateWidth base ell t q))
      (fun i => (i.castAdd (FiveDomainWiring.stateWidth base ell t q)).natAdd 1))
    (fun i => ((i.natAdd (FiveDomainWiring.contextWidth base ell t)).natAdd (FiveDomainWiring.cipherWidth base ell t)).natAdd 1)

def reframe {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    NandArithmetic.Circuit ((FiveDomainWiring.cipherWidth base ell t+FiveDomainWiring.stateWidth base ell t q)+1)
      (FiveDomainWiring.stateWidth base ell t q) :=
  (((Gates.constant true).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd
      (FiveDomainWiring.cipherWidth base ell t+FiveDomainWiring.stateWidth base ell t q))).fanout
    (NandArithmetic.Circuit.select (Fin.castAdd 1))).mapOutput (replaceIndex base ell t q)

theorem reframe_eval {p c ell t q : Nat} (base : Primitive (p+1) c)
    (challenge : Bits (FiveDomainWiring.cipherWidth base ell t)) (old : Bits (FiveDomainWiring.stateWidth base ell t q)) (seed : Bits 1) :
    (reframe base ell t q).eval (Fin.append (Fin.append challenge old) seed) = replace base challenge old := by
  have ht : ((Gates.constant true).relabel (fun _ : Fin 1 => (0 : Fin 1).natAdd
      (FiveDomainWiring.cipherWidth base ell t+FiveDomainWiring.stateWidth base ell t q))).eval
      (Fin.append (Fin.append challenge old) seed) = fun _ : Fin 1 => true := by funext i; simp
  have hr : Fin.append (Fin.append challenge old) seed ∘ Fin.castAdd 1 = Fin.append challenge old := by funext i; simp
  rw [reframe,NandArithmetic.Circuit.eval_mapOutput,NandArithmetic.Circuit.eval_fanout,ht,NandArithmetic.Circuit.eval_select,hr]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [replaceIndex,replace]
  · simp [replaceIndex,replace]

theorem replace_state {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (rows : Rows base ell t q) (challenge : FrontendCodec.Cipher ell c t) :
    replace base (FrontendCodec.encodeCipher challenge) (state ctx rows) =
      state (SamplingTwoStage.postContext base ctx.pub challenge) rows := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [replace,state,SamplingTwoStage.postContext,FiveDomainWiring.state,FiveDomainWiring.context,FrontendCodec.encodeCipher]
  · simp [replace,state,FiveDomainWiring.state,SamplingTwoStage.postContext]

theorem reframe_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    (reframe base ell t q).gates = 2 := by simp [reframe,Gates.constantCost]

end NuSeal.NativeCCA.PhaseCircuit
