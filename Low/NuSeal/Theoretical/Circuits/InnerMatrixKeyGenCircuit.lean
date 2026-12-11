import Theoretical.Circuits.InnerMatrixKeyGenCircuitInputs

/-!
# Ordinary-bit NAND key generation with dynamic original G,t

The fixed-weight sampler is executed once and its output is shared by every
row dot product. Every A entry is sampled from its original tape. The a_L
matrix-vector product uses full NAND multiply/add/reduce stages. No matrix
multiplication or arithmetic primitive is a unit-cost machine callback.
-/
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.InnerMatrixKeyGenCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme Matrix
open InnerMatrixEncryptionCircuit
open scoped BigOperators

def stageLength (c : Config) := inputLength c+(c.m+2)
def zeroWire (c : Config) : Fin (stageLength c) := (KESelectorCircuit.zero c.m).natAdd (inputLength c)
def oneWire (c : Config) : Fin (stageLength c) := (KESelectorCircuit.one c.m).natAdd (inputLength c)
def xWire (c : Config) (j : Fin c.m) : Fin (stageLength c) := (j.castAdd 2).natAdd (inputLength c)

def frame (c : Config) (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) : Fin (stageLength c) → Bool :=
  Fin.append x (KESelectorCircuit.pinned s)

@[simp] theorem frame_zero (c : Config) (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    frame c x s (zeroWire c) = false := by simp [frame, zeroWire]
@[simp] theorem frame_one (c : Config) (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    frame c x s (oneWire c) = true := by simp [frame, oneWire]
@[simp] theorem frame_x (c : Config) (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) (j : Fin c.m) :
    frame c x s (xWire c j) = s j := by simp [frame, xWire]
@[simp] theorem frame_raw (c : Config) (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool)
    (i : Fin (inputLength c)) : frame c x s (i.castAdd (c.m+2)) = x i := by simp [frame]

/-- One actual combinatorial sampler, shared by all subsequent arithmetic. -/
def sampleFrameCircuit (c : Config) (hn : 0 < c.n) : Circuit (inputLength c) (stageLength c) :=
  (Circuit.select id).fanout
    (((FixedWeightCircuit.samplerCircuit c hn).relabel (rankWire c)).fanout
      (KESelectorCircuit.constants (seed c hn)))

theorem sampleFrameCircuit_eval (c : Config) (hn : 0 < c.n) (x : Fin (inputLength c) → Bool) :
    (sampleFrameCircuit c hn).eval x = frame c x (sampleX c (decodeTape c x)) := by
  simp only [sampleFrameCircuit, Circuit.eval_fanout, Circuit.eval_select, Function.comp_id,
    Circuit.eval_relabel, FixedWeightCircuit.samplerCircuit_eval, KESelectorCircuit.constants_eval]
  rfl

@[simp] theorem sampleFrameCircuit_gates (c : Config) (hn : 0 < c.n) :
    (sampleFrameCircuit c hn).gates = FixedWeightCircuit.gateBudget c.rankWidth c.m + 3 := by
  simp [sampleFrameCircuit]

def aWord (c : Config) (i : Fin c.n) (j : Fin c.m) : Circuit (stageLength c) (c.bq+1) :=
  Circuit.modWord (oneWire c)
    (Circuit.select (fun b => (aWire c i j b).castAdd (c.m+2))) c.bq c.q

def gtWord (c : Config) (f : GTField c) : Circuit (stageLength c) (c.bq+1) :=
  Circuit.modWord (oneWire c)
    (Circuit.select (fun b => (gtWire c f b).castAdd (c.m+2))) c.bq c.q

def xWord (c : Config) (j : Fin c.m) : Circuit (stageLength c) (c.bq+1) :=
  bitWord (zeroWire c) (xWire c j) c.bq

theorem aWord_value (c : Config) (hc : c.Fits) (i : Fin c.n) (j : Fin c.m)
    (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    wordValue ((aWord c i j).eval (frame c x s)) = (sampleA c (decodeTape c x) i j).val := by
  rw [aWord, Circuit.modWord_value _ _ _ _ _ (frame_one c x s) c.q_pos hc]
  have he : (Circuit.select (fun b => (aWire c i j b).castAdd (c.m+2))).eval (frame c x s) =
      x ∘ aWire c i j := by funext b; simp
  rw [he]
  simp [sampleA, decodeTape, residue, ZMod.val_natCast, ModuloSampler.bitsNat_eq_wordValue]

theorem gtWord_value (c : Config) (hc : c.Fits) (f : GTField c)
    (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    wordValue ((gtWord c f).eval (frame c x s)) = (gtValue c x f).val := by
  rw [gtWord, Circuit.modWord_value _ _ _ _ _ (frame_one c x s) c.q_pos hc]
  have he : (Circuit.select (fun b => (gtWire c f b).castAdd (c.m+2))).eval (frame c x s) =
      x ∘ gtWire c f := by funext b; simp
  rw [he]
  simp [gtValue, ZMod.val_natCast]

@[simp] theorem aWord_cast (c : Config) (hc : c.Fits) (i : Fin c.n) (j : Fin c.m)
    (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    (wordValue ((aWord c i j).eval (frame c x s)) : ZMod c.q) = sampleA c (decodeTape c x) i j := by
  rw [aWord_value c hc, ZMod.natCast_zmod_val]

@[simp] theorem xWord_cast (c : Config) (j : Fin c.m)
    (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    (wordValue ((xWord c j).eval (frame c x s)) : ZMod c.q) = bitScalar c (s j) := by
  rw [xWord, bitWord_value _ _ _ _ (frame_zero c x s), frame_x]
  cases s j <;> simp [bitValue, bitScalar]

def alWord (c : Config) (i : Fin c.n) : Circuit (stageLength c) (c.bq+1) :=
  dotCircuit (zeroWire c) (oneWire c) c.bq c.q
    (List.ofFn (fun j : Fin c.m => (aWord c i j, xWord c j)))

theorem alWord_value (c : Config) (hc : c.Fits) (i : Fin c.n)
    (x : Fin (inputLength c) → Bool) (s : Fin c.m → Bool) :
    wordValue ((alWord c i).eval (frame c x s)) =
      ((sampleA c (decodeTape c x)).mulVec (fun j => bitScalar c (s j)) i).val := by
  rw [alWord, dotCircuit_value _ _ _ _ _ _ (frame_zero c x s) (frame_one c x s) c.q_pos hc]
  simp [dotValue, List.map_ofFn, List.sum_ofFn, aWord_cast c hc, Matrix.mulVec, dotProduct]

def publicWord (c : Config) : PublicField c → Circuit (stageLength c) (c.bq+1)
  | .inl (.inl ij) => aWord c ij.1 ij.2
  | .inl (.inr i) => alWord c i
  | .inr (.inl ij) => gtWord c (.inl ij)
  | .inr (.inr i) => gtWord c (.inr i)

theorem publicWord_value (c : Config) (hc : c.Fits) (f : PublicField c)
    (x : Fin (inputLength c) → Bool) :
    wordValue ((publicWord c f).eval (frame c x (sampleX c (decodeTape c x)))) =
      (publicValues c (keyGen c (decodeG c x) (decodeT c x) (decodeTape c x)).1 f).val := by
  rcases f with (ij | i) | (ij | i)
  · exact aWord_value c hc _ _ _ _
  · exact alWord_value c hc _ _ _
  · exact gtWord_value c hc _ _ _
  · exact gtWord_value c hc _ _ _

theorem publicWord_eval (c : Config) (hc : c.Fits) (f : PublicField c)
    (x : Fin (inputLength c) → Bool) :
    (publicWord c f).eval (frame c x (sampleX c (decodeTape c x))) =
      KEStatementEncoding.encodeNat (c.bq+1)
        (publicValues c (keyGen c (decodeG c x) (decodeT c x) (decodeTape c x)).1 f).val := by
  rw [← KEStatementEncoding.encodeNat_decodeNat
    ((publicWord c f).eval (frame c x (sampleX c (decodeTape c x)))),
    KEStatementEncoding.decodeNat_eq_wordValue, publicWord_value c hc]

/-- Canonical public key followed by the actual sampled fixed-weight secret bits. -/
def outputCircuit (c : Config) : Circuit (stageLength c) (outputLength c) :=
  Circuit.bundle (Fin.addCases
    (fun p => (publicWord c ((Fintype.equivFin (PublicField c)).symm (finProdFinEquiv.symm p).1)).mapOutput
      (fun _ : Fin 1 => (finProdFinEquiv.symm p).2.castSucc))
    (fun j => Circuit.select (fun _ : Fin 1 => xWire c j)))

def circuit (c : Config) (hn : 0 < c.n) : Circuit (inputLength c) (outputLength c) :=
  (sampleFrameCircuit c hn).comp (outputCircuit c)

theorem circuit_eval (c : Config) (hc : c.Fits) (hn : 0 < c.n) (x : Fin (inputLength c) → Bool) :
    (circuit c hn).eval x = outputBits c (keyGen c (decodeG c x) (decodeT c x) (decodeTape c x)) := by
  rw [circuit, Circuit.eval_comp, sampleFrameCircuit_eval]
  funext p
  refine Fin.addCases (fun f => ?_) (fun j => ?_) p
  · simp only [outputCircuit, Circuit.eval_bundle, Fin.addCases_left,
      Circuit.eval_mapOutput, Function.comp_apply, outputBits, Fin.append_left,
      publicWord_eval c hc]
    simp [KEStatementEncoding.encodeNat, BitVec.getLsbD_ofNat]
    have hm := Nat.mod_lt f.val (show 0 < c.bq by simp [Config.bq])
    simp [hm, Nat.le_of_lt hm]
  · simp [outputCircuit, outputBits, frame, xWire, keyGen]

theorem circuit_original (c : Config) (hc : c.Fits) (hn : 0 < c.n)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    (circuit c hn).eval (rawInput c G t tape) = outputBits c (keyGen c G t tape) := by
  rw [circuit_eval c hc, decodeG_original c hc, decodeT_original c hc, decodeTape_original]

end NuSeal.InnerMatrixKeyGenCircuit
