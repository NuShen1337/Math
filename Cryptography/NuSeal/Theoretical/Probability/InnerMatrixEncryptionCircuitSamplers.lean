import Theoretical.Circuits.InnerMatrixEncryptionCircuitRawInputs
import Theoretical.Probability.GaussianTableTM2

set_option backward.isDefEq.respectTransparency false

/-!
# Physical original tape samplers feeding modular inner encryption

The original finite Gaussian table is scanned by the existing NAND sampler.
Its index j is then reduced and shifted by -n² using real NAND arithmetic.
The integer-to-residue operation is executed, not left as a free observation.
-/
noncomputable section
namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme
open scoped BigOperators

/-- Execute (index-center) mod q, with full products/carries before reduction. -/
def shiftedResidue {m t : Nat} (zero one : Fin m) (w q center : Nat)
    (index : Circuit m t) : Circuit m (w+1) :=
  affineMod zero one w q (constantWord one w q (-(center : ZMod q)).val)
    (Circuit.modWord one index w q) (constantWord one w q 1)

theorem shiftedResidue_cast {m t : Nat} (zero one : Fin m) (w q center : Nat)
    (index : Circuit m t) (x : Fin m → Bool) (hz : x zero = false) (ho : x one = true)
    (hq : 0 < q) (hfit : q ≤ 2^w) :
    (wordValue ((shiftedResidue zero one w q center index).eval x) : ZMod q) =
      (wordValue (index.eval x) : ZMod q) - (center : ZMod q) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [shiftedResidue, affineMod_value _ _ _ _ _ _ _ _ hz ho hq hfit]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [constantWord_cast _ _ _ _ _ ho hq hfit,
    Circuit.modWord_value _ _ _ _ _ ho hq hfit,
    constantWord_cast _ _ _ _ _ ho hq hfit]
  simp only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_one, mul_one]
  ring

theorem shiftedResidue_gates_le {m t : Nat} (zero one : Fin m) (w q center : Nat)
    (index : Circuit m t) :
    (shiftedResidue zero one w q center index).gates ≤
      index.gates + 3 + t*(48*(w+1)+2) + affineGateBound w := by
  have h := affineMod_gates_le zero one w q (constantWord one w q (-(center : ZMod q)).val)
    (Circuit.modWord one index w q) (constantWord one w q 1)
  simp only [constantWord_gates, Circuit.gates_modWord] at h
  unfold shiftedResidue
  omega

/-- Per-field sampler syntax. Public fields stay dynamic. -/
def rawFieldCircuit (c : Config) : Field c → Circuit (rawLength c+2) (c.bq+1)
  | .inl f => extendWord (KESelectorCircuit.zero (rawLength c))
      (Circuit.select (fun b => (rawPublicWire c f b).castAdd 2)) 1
  | .inr (.inl f) => Circuit.modWord (KESelectorCircuit.one (rawLength c))
      (Circuit.select (fun b => (rawMaskWire c f b).castAdd 2)) c.bq c.q
  | .inr (.inr f) => shiftedResidue (KESelectorCircuit.zero (rawLength c))
      (KESelectorCircuit.one (rawLength c)) c.bq c.q (c.n^2)
      ((GaussianTableTM2.circuit c).relabel (fun b => (rawNoiseWire c f b).castAdd 2))

theorem rawFieldCircuit_cast (c : Config) (hc : c.Fits) (f : Field c)
    (x : Fin (rawLength c) → Bool) :
    (wordValue ((rawFieldCircuit c f).eval (KESelectorCircuit.pinned x)) : ZMod c.q) =
      rawValues c x f := by
  rcases f with p | (r | e)
  · rw [rawFieldCircuit, extendWord_value _ _ _ _ (KESelectorCircuit.pinned_zero x)]
    simp only [Circuit.eval_select, rawValues, Sum.elim_inl]
    congr 1
    apply congrArg wordValue
    funext b
    simp
  · rw [rawFieldCircuit, Circuit.modWord_value _ _ _ _ _
      (KESelectorCircuit.pinned_one x) c.q_pos hc]
    have he : (Circuit.select (fun b => (rawMaskWire c r b).castAdd 2)).eval
        (KESelectorCircuit.pinned x) = x ∘ rawMaskWire c r := by funext b; simp
    rw [he]
    simp [rawValues, residue, ModuloSampler.bitsNat_eq_wordValue]
  · rw [rawFieldCircuit, shiftedResidue_cast _ _ _ _ _ _ _
      (KESelectorCircuit.pinned_zero x) (KESelectorCircuit.pinned_one x) c.q_pos hc]
    rw [Circuit.eval_relabel]
    have he : KESelectorCircuit.pinned x ∘ (fun b => (rawNoiseWire c e b).castAdd 2) =
        x ∘ rawNoiseWire c e := by funext b; simp
    rw [he, GaussianTableTM2.circuit_value]
    simp [rawValues, sampleNoise, tableInteger]

/-- Assemble the arithmetic-stage input physically from the complete raw tape. -/
def samplerCircuit (c : Config) : Circuit (rawLength c) (inputLength c) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (rawMessageWire c))).comp
    (Circuit.bundle (Fin.lastCases
      (Circuit.select (fun _ : Fin 1 => (rawMessageWire c).castAdd 2))
      (fun p => (rawFieldCircuit c ((Fintype.equivFin (Field c)).symm (finProdFinEquiv.symm p).1)).mapOutput
        (fun _ : Fin 1 => (finProdFinEquiv.symm p).2))))

theorem samplerCircuit_message (c : Config) (x : Fin (rawLength c) → Bool) :
    (samplerCircuit c).eval x (messageWire c) = x (rawMessageWire c) := by
  simp [samplerCircuit, messageWire]

theorem samplerCircuit_field (c : Config) (x : Fin (rawLength c) → Bool) (f : Field c) :
    (samplerCircuit c).eval x ∘ fieldWire c f =
      (rawFieldCircuit c f).eval (KESelectorCircuit.pinned x) := by
  funext b
  simp only [samplerCircuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval]
  change (Circuit.bundle _).eval (KESelectorCircuit.pinned x) (fieldWire c f b) = _
  rw [Circuit.eval_bundle]
  simp only [fieldWire, Fin.lastCases_castSucc, Circuit.eval_mapOutput, Function.comp_apply]
  change (rawFieldCircuit c ((Fintype.equivFin (Field c)).symm
    (finProdFinEquiv.symm (finProdFinEquiv ((Fintype.equivFin (Field c)) f,b))).1)).eval
      (KESelectorCircuit.pinned x)
      (finProdFinEquiv.symm (finProdFinEquiv ((Fintype.equivFin (Field c)) f,b))).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem samplerCircuit_values (c : Config) (hc : c.Fits) (x : Fin (rawLength c) → Bool) :
    inputValue c ((samplerCircuit c).eval x) = rawValues c x := by
  funext f
  rw [inputValue, samplerCircuit_field, rawFieldCircuit_cast c hc]

/-- The full circuit consumes raw bits, then samples and executes the original formula. -/
def rawEncryptionCircuit (c : Config) : Circuit (rawLength c) c.payloadLength :=
  (samplerCircuit c).comp (encryptionCircuit c)

theorem rawEncryptionCircuit_eval (c : Config) (hc : c.Fits) (x : Fin (rawLength c) → Bool) :
    (rawEncryptionCircuit c).eval x = encodePayload c
      (encrypt c (decodePublicKey c (rawValues c x)) (x (rawMessageWire c))
        (decodeRandomness c (rawValues c x))) := by
  rw [rawEncryptionCircuit, Circuit.eval_comp, encryptionCircuit_eval c hc,
    samplerCircuit_values c hc, samplerCircuit_message]

/-- Exact original encryptTape, including all finite residue/noise sampler biases. -/
theorem rawEncryptionCircuit_original (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (b : Bool) (tape : EncryptionTape c) :
    (rawEncryptionCircuit c).eval (rawInput c pk b tape) =
      encryptPayload c pk b tape := by
  rw [rawEncryptionCircuit_eval c hc, rawValues_original c hc, rawInput_message,
    encrypt_decode_inputFields]
  rfl

end NuSeal.InnerMatrixEncryptionCircuit
