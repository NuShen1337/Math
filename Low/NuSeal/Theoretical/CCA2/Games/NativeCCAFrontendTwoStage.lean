import Theoretical.CCA2.Games.NativeCCAFrontendRefinement
import Theoretical.CCA2.Sampling.NativeCCATwoStageLazy
import Theoretical.CCA2.Games.NativeCCAGameGap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! The original two-stage wire interface: stage one sees only its input,
outputs two message bits and retained state; stage two gets that state and
the complete serialized challenge. The same public history crosses stages.
All identities are pathwise, including zero-probability paths.
-/
namespace NuSeal.NativeCCA.Frontend
open EncodedOracleDAG ClassicalOracleBackend FiniteRealLaw

def resultProgram {p c ell t n m : Nat} {R : Type*} {base : Primitive (p+1) c}
    (source : Circuit (Sig base ell t) n m) (input : Bits n) (result : Bits m → R) :
    IP base ell t R (publicCalls source.program) (decryptCalls source.program) :=
  InteractionBudget.cast (by omega) (by omega)
    (compile source.program input (fun wires => .done (result (wires ∘ source.output))) (q := 0) (d := 0))

theorem runTable_resultProgram {p c ell t n m : Nat} {R : Type*} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c)
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : Option (FrontendCodec.Cipher ell c t))
    (source : Circuit (Sig base ell t) n m) (input : Bits n) (result : Bits m → R) (seeds : List (Bits ell)) :
    Interaction.runTable enc o challenge (resultProgram source input result) seeds =
      let pre := run o (Interaction.tableOracle enc o challenge) source.program input seeds
      (result (pre.1 ∘ source.output),pre.2) := by
  simp only [resultProgram,InteractionBudget.runTable_cast,runTable_compile,Interaction.runTable]

theorem runReal_resultProgram {p c ell t n m : Nat} {R : Type*} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : Option (FrontendCodec.Cipher ell c t))
    (source : Circuit (Sig base ell t) n m) (input : Bits n) (result : Bits m → R) (seeds : List (Bits ell)) :
    Interaction.runReal enc dec o challenge (resultProgram source input result) seeds =
      let pre := run o (fun _ => decryptionOracle enc dec o challenge) source.program input seeds
      (result (pre.1 ∘ source.output),pre.2) := by
  simp only [resultProgram,InteractionBudget.runReal_cast,runReal_compile,Interaction.runReal]

def readFirst {s : Nat} (raw : Bits (2+s)) : Interaction.FirstResult (Bits s) :=
  ((raw ((0 : Fin 2).castAdd s),raw ((1 : Fin 2).castAdd s)),fun i => raw (i.natAdd 2))

def secondInput {n s ell c t : Nat} (input : Bits n) (state : Bits s) (challenge : FrontendCodec.Cipher ell c t) :
    Bits (n+(s+TableLogic.cipherWidth (ell*c) t)) :=
  Fin.append input (Fin.append state (FrontendCodec.encodeCipher challenge))

def first {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (source : Circuit (Sig base ell t) n (2+s)) (input : Bits n) := resultProgram source input readFirst
def second {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (source : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1)
    (input : Bits n) (state : Bits s) (challenge : FrontendCodec.Cipher ell c t) :=
  resultProgram source (secondInput input state challenge) (fun raw => raw (0 : Fin 1))

def fixedTable {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c)
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : FrontendCodec.Cipher ell c t)
    (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n) :
    Bool × List (Bits ell) :=
  let pre := run o (Interaction.tableOracle enc o none) source0.program input []
  let retained := readFirst (pre.1 ∘ source0.output)
  let post := run o (Interaction.tableOracle enc o (some challenge)) source1.program
    (secondInput input retained.2 challenge) pre.2
  ((post.1 ∘ source1.output) (0 : Fin 1),post.2)

theorem fixedTable_refinement {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c)
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (challenge : FrontendCodec.Cipher ell c t)
    (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n) :
    TwoStageLazy.fixedChallengeRun enc o challenge (first source0 input) (second source1 input) =
      fixedTable enc o challenge source0 source1 input := by
  simp only [TwoStageLazy.fixedChallengeRun,first,second,runTable_resultProgram,fixedTable]

def realCCA {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (star : Bits ell) (branch : Bool)
    (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n) :
    Bool × List (Bits ell) :=
  let pre := run o (fun _ => decryptionOracle enc dec o none) source0.program input []
  let retained := readFirst (pre.1 ∘ source0.output)
  let challenge := encrypt enc o star (Interaction.chosen branch retained.1)
  let post := run o (fun _ => decryptionOracle enc dec o (some challenge)) source1.program
    (secondInput input retained.2 challenge) pre.2
  ((post.1 ∘ source1.output) (0 : Fin 1),post.2)

theorem realCCA_refinement {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (o : Oracles (Bits ell) (Tape base ell) (Bits t)) (star : Bits ell) (branch : Bool)
    (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n) :
    Interaction.runRealCCA enc dec o star branch (first source0 input) (second source1 input) =
      realCCA enc dec o star branch source0 source1 input := by
  simp only [Interaction.runRealCCA,first,second,runReal_resultProgram,realCCA]

/-- Every finite observation of the full result and query history has the
same law, for any finite distribution over complete oracle functions.
-/
theorem realCCA_observation_law {p c ell t n s : Nat} {Out : Type*} [Fintype Out]
    {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (mu : FiniteRealLaw (Bits ell → InteractionLazy.Bundle (Tape base ell) (Bits t)))
    (star : Bits ell) (branch : Bool)
    (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n)
    (observe : Bool × List (Bits ell) → Out) :
    mu.map (fun full => observe (Interaction.runRealCCA enc dec (InteractionLazy.oracles full) star branch
      (first source0 input) (second source1 input))) =
      mu.map (fun full => observe (realCCA enc dec (InteractionLazy.oracles full) star branch source0 source1 input)) := by
  congr 1
  funext full
  rw [realCCA_refinement]

noncomputable def realProbability {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (star : Bits ell) (branch : Bool) (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n) : ℝ :=
  (uniform (Bits ell → InteractionLazy.Bundle (Tape base ell) (Bits t))).prob fun full =>
    (realCCA enc dec (InteractionLazy.oracles full) star branch source0 source1 input).1 = true

theorem realProbability_eq {p c ell t n s : Nat} {base : Primitive (p+1) c}
    (enc : Bits ell → Tape base ell → Core ell c) (dec : Core ell c → Option (Bits ell))
    (star : Bits ell) (branch : Bool) (source0 : Circuit (Sig base ell t) n (2+s))
    (source1 : Circuit (Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1) (input : Bits n) :
    GameGap.realProbability enc dec star branch (first source0 input) (second source1 input) =
      realProbability enc dec star branch source0 source1 input := by
  simp only [GameGap.realProbability,realProbability,realCCA_refinement]

end NuSeal.NativeCCA.Frontend
