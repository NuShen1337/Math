import Theoretical.CCA2.Games.NativeCCAResponseHeader

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Literal bit-wire layout of the ciphertext-only CPA response. Only PK
and one bit cipher are external. Every seed, source-context, header, vector
encryption, controller and orientation bit comes from its own fair tape.
-/
namespace NuSeal.NativeCCA.ResponseWiring
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage

variable {p c ell t a s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t (p+a) s) (source1 : Second base ell t (p+a) s)

abbrev controllerCoins := QueryController.coinWidth base source0 source1
abbrev tailFair := controllerCoins base source0 source1+1
abbrev tailEncrypt := ell*base.coins+tailFair base source0 source1
abbrev tailHeader := ResponseHeader.width t+tailEncrypt base source0 source1
abbrev tailContext := a+tailHeader base source0 source1
abbrev tailRight := ell+tailContext base source0 source1
abbrev coins := ell+tailRight base source0 source1
abbrev rawWidth := (p+c)+coins base source0 source1
abbrev workWidth := rawWidth base source0 source1+ell*c

def pack (left right : Bits ell) (ctx : Bits a) (header : Bits (ResponseHeader.width t))
    (enc : Bits (ell*base.coins)) (control : Bits (controllerCoins base source0 source1)) (fair : Bits 1) :
    Bits (coins base source0 source1) :=
  Fin.append left (Fin.append right (Fin.append ctx (Fin.append header (Fin.append enc (Fin.append control fair)))))

def raw (pub : Bits p) (challenge : Bits c) (left right : Bits ell) (ctx : Bits a) (header : Bits (ResponseHeader.width t))
    (enc : Bits (ell*base.coins)) (control : Bits (controllerCoins base source0 source1)) (fair : Bits 1) :
    Bits (rawWidth base source0 source1) := Fin.append (Fin.append pub challenge) (pack base source0 source1 left right ctx header enc control fair)

def coinIndex (i : Fin (coins base source0 source1)) : Fin (rawWidth base source0 source1) := i.natAdd (p+c)
def pubIndex (i : Fin p) : Fin (rawWidth base source0 source1) := (i.castAdd c).castAdd (coins base source0 source1)
def challengeIndex (i : Fin c) : Fin (rawWidth base source0 source1) := (i.natAdd p).castAdd (coins base source0 source1)
def leftIndex (i : Fin ell) : Fin (rawWidth base source0 source1) := coinIndex base source0 source1 (i.castAdd (tailRight base source0 source1))
def rightIndex (i : Fin ell) : Fin (rawWidth base source0 source1) := coinIndex base source0 source1 ((i.castAdd (tailContext base source0 source1)).natAdd ell)
def contextIndex (i : Fin a) : Fin (rawWidth base source0 source1) :=
  coinIndex base source0 source1 (((i.castAdd (tailHeader base source0 source1)).natAdd ell).natAdd ell)
def headerIndex (i : Fin (ResponseHeader.width t)) : Fin (rawWidth base source0 source1) :=
  coinIndex base source0 source1 ((((i.castAdd (tailEncrypt base source0 source1)).natAdd a).natAdd ell).natAdd ell)
def encryptIndex (i : Fin (ell*base.coins)) : Fin (rawWidth base source0 source1) :=
  coinIndex base source0 source1 (((((i.castAdd (tailFair base source0 source1)).natAdd (ResponseHeader.width t)).natAdd a).natAdd ell).natAdd ell)
def controlIndex (i : Fin (controllerCoins base source0 source1)) : Fin (rawWidth base source0 source1) :=
  coinIndex base source0 source1 ((((((i.castAdd 1).natAdd (ell*base.coins)).natAdd (ResponseHeader.width t)).natAdd a).natAdd ell).natAdd ell)
def fairIndex (i : Fin 1) : Fin (rawWidth base source0 source1) :=
  coinIndex base source0 source1 ((((((i.natAdd (controllerCoins base source0 source1)).natAdd (ell*base.coins)).natAdd (ResponseHeader.width t)).natAdd a).natAdd ell).natAdd ell)

def hybridLabels : Fin (WordHybrid.inputWidth p c ell+ell*base.coins) → Fin (rawWidth base source0 source1) :=
  Fin.addCases (Fin.addCases (pubIndex base source0 source1)
    (Fin.addCases (leftIndex base source0 source1) (Fin.addCases (rightIndex base source0 source1) (challengeIndex base source0 source1))))
    (encryptIndex base source0 source1)

def controllerLabels : Fin (QueryController.rawWidth base source0 source1) → Fin (workWidth base source0 source1) :=
  Fin.addCases
    (Fin.addCases (fun i => (leftIndex base source0 source1 i).castAdd (ell*c))
      (Fin.addCases (fun i => (pubIndex base source0 source1 i).castAdd (ell*c))
        (Fin.addCases
          (Fin.addCases (fun i => (pubIndex base source0 source1 i).castAdd (ell*c))
            (fun i => (contextIndex base source0 source1 i).castAdd (ell*c)))
          (Fin.addCases (Fin.natAdd (rawWidth base source0 source1))
            (fun i => (headerIndex base source0 source1 i).castAdd (ell*c))))))
    (fun i => (controlIndex base source0 source1 i).castAdd (ell*c))

def orientationLabels (j : Fin ell) : Fin 4 → Fin (workWidth base source0 source1+1) :=
  ![((leftIndex base source0 source1 j).castAdd (ell*c)).castAdd 1,
    ((rightIndex base source0 source1 j).castAdd (ell*c)).castAdd 1,
    (0 : Fin 1).natAdd (workWidth base source0 source1),
    ((fairIndex base source0 source1 0).castAdd (ell*c)).castAdd 1]

theorem hybridLabels_eval (pub : Bits p) (challenge : Bits c) (left right : Bits ell) (ctx : Bits a)
    (header : Bits (ResponseHeader.width t)) (enc : Bits (ell*base.coins))
    (control : Bits (controllerCoins base source0 source1)) (fair : Bits 1) :
    raw base source0 source1 pub challenge left right ctx header enc control fair ∘ hybridLabels base source0 source1 =
      Fin.append (WordHybrid.input pub left right challenge) enc := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [hybridLabels,raw,pack,pubIndex,WordHybrid.input]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp [hybridLabels,raw,pack,leftIndex,coinIndex,WordHybrid.input]
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
          simp [hybridLabels,raw,pack,rightIndex,coinIndex,challengeIndex,WordHybrid.input]
  · simp [hybridLabels,raw,pack,encryptIndex,coinIndex]

theorem controllerLabels_eval (pub : Bits p) (challenge : Bits c) (left right : Bits ell) (ctx : Bits a)
    (header : ResponseHeader.Header t) (enc : Bits (ell*base.coins))
    (control : Bits (controllerCoins base source0 source1)) (fair : Bits 1) (word : Fin ell → Bits c) :
    Fin.append (raw base source0 source1 pub challenge left right ctx (ResponseHeader.encode header) enc control fair)
      (Circuit.flattenBundle word) ∘ controllerLabels base source0 source1 =
      Fin.append (QueryController.input base left pub (Fin.append pub ctx) (ConcreteCollector.packet word header)) control := by
  rw [QueryController.input,TwoStageWiring.input,ResponseHeader.cipher_encode]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [controllerLabels,raw,pack,leftIndex,coinIndex]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp [controllerLabels,raw,pack,pubIndex]
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
            simp [controllerLabels,raw,pack,pubIndex,contextIndex,coinIndex]
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
            simp [controllerLabels,raw,pack,headerIndex,coinIndex]
  · simp [controllerLabels,raw,pack,controlIndex,coinIndex]

theorem orientationLabels_eval (pub : Bits p) (challenge : Bits c) (left right : Bits ell) (ctx : Bits a)
    (header : Bits (ResponseHeader.width t)) (enc : Bits (ell*base.coins))
    (control : Bits (controllerCoins base source0 source1)) (fair : Bits 1) (word : Bits (ell*c)) (decoded : Bits 1) (j : Fin ell) :
    Fin.append (Fin.append (raw base source0 source1 pub challenge left right ctx header enc control fair) word) decoded ∘
      orientationLabels base source0 source1 j = ![left j,right j,decoded 0,fair 0] := by
  funext i
  fin_cases i <;> simp [orientationLabels,raw,pack,leftIndex,rightIndex,fairIndex,coinIndex]

end NuSeal.NativeCCA.ResponseWiring
