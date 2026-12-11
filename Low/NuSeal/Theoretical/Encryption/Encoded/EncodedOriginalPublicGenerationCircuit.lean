import Theoretical.Encryption.Encoded.EncodedOriginalPublicGenerationInputs

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Original public metadata from one common Comp and the actual M keygen DAG

The graph is fixed before the source code arrives. It retains the code and full
compiler tape, computes G,t once, and wires them into the original M sampler.
The complete M keygen tape is private input and is absent from the public output.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPublicGeneration
open InnerMatrixScheme EncodedOriginalPayload CompilerCompCircuit CompilerCompAssembly
open FiniteRealLaw NandArithmetic

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

def inputLength : Nat := commonInputLength g N+keyTapeWidth (Generated.config g N)
def sourceWidth : Nat := CompilerCompStatementFormat.sourceLength (statementLayout g N) ((commonShape g N).w+1)
def frameWidth : Nat := inputLength g N+(2+sourceWidth g N)

def rawInput (code : Bits s) (data : Generated.Data g N) : Bits (inputLength g N) :=
  Fin.append (Fin.append code data.1) (encodeKeyTape (Generated.config g N) data.2)

def frame (code : Bits s) (data : Generated.Data g N) : Bits (frameWidth g N) :=
  Fin.append (rawInput g N code data)
    (CompilerCompStatementFormat.packedInput (CompilerCompStatementFormat.sourceBits (statementLayout g N) ((commonShape g N).w+1)
      (commonTypedStatement g N code data.1)))

/-- The common compiler occurs once; the other branch only retains input wires. -/
def frameCircuit : Circuit (inputLength g N) (frameWidth g N) :=
  (Circuit.select id).fanout
    (((KESelectorCircuit.constants (commonSeed g N)).fanout (statementSourceCircuit g N)).relabel
      (fun i => i.castAdd (keyTapeWidth (Generated.config g N))))

theorem frameCircuit_eval (code : Bits s) (data : Generated.Data g N) :
    (frameCircuit g N).eval (rawInput g N code data) = frame g N code data := by
  simp only [frameCircuit, Circuit.eval_fanout, Circuit.eval_select, Function.comp_id,
    Circuit.eval_relabel]
  simp only [rawInput, Function.comp_def, Fin.append_left]
  rw [KESelectorCircuit.constants_eval]
  change Fin.append (rawInput g N code data) (Fin.append (fun i : Fin 2 => i.val == 1)
    ((statementSourceCircuit g N).eval (Fin.append code data.1))) = _
  rw [statementSourceCircuit_eval g N code data.1]
  rfl

def gtCoordinates (f : InnerMatrixKeyGenCircuit.GTField (Generated.config g N)) :
    Fin (statementLayout g N).rows × Fin ((statementLayout g N).coefficients+1) :=
  Sum.elim (fun ij => (ij.1,ij.2.castSucc))
    (fun i => (i,Fin.last (statementLayout g N).coefficients)) f

theorem residue_eq_val {q : Nat} [NeZero q] (z : Int) :
    KEStatementEncoding.residue q z = (z : ZMod q).val := by
  unfold KEStatementEncoding.residue
  simpa only [Int.toNat_natCast] using congrArg Int.toNat (ZMod.val_intCast (n := q) z).symm

theorem sourceValues_generated (code : Bits s) (tape : Generated.CompilerTape g N)
    (f : InnerMatrixKeyGenCircuit.GTField (Generated.config g N)) :
    CompilerCompStatementFormat.sourceValues (statementLayout g N) (commonTypedStatement g N code tape)
      (gtCoordinates g N f).1 (gtCoordinates g N f).2 =
      (InnerMatrixKeyGenCircuit.gtValues (Generated.config g N) (Generated.G g N code tape) (Generated.t g N code tape) f).val := by
  let : NeZero (statementLayout g N).q := ⟨Nat.ne_of_gt (Generated.config g N).q_pos⟩
  rw [commonTypedStatement_generated]
  cases f <;> simp only [gtCoordinates, Sum.elim_inl, Sum.elim_inr, CompilerCompStatementFormat.sourceValues,
    Fin.lastCases_castSucc, Fin.lastCases_last, InnerMatrixKeyGenCircuit.gtValues, Generated.G, Generated.t]
  all_goals exact residue_eq_val _

/-- Resize a computed residue by literal bit wires and a generated zero wire. -/
def gtSourceWire (f : InnerMatrixKeyGenCircuit.GTField (Generated.config g N)) (b : Fin (Generated.config g N).bq) :
    Fin (2+sourceWidth g N) :=
  if h : b.val < (commonShape g N).w+1 then
    (finProdFinEquiv (finProdFinEquiv (gtCoordinates g N f), ⟨b.val,h⟩)).natAdd 2
  else CompilerCompStatementFormat.zero (statementLayout g N) ((commonShape g N).w+1)

theorem gtSourceWire_eval (code : Bits s) (data : Generated.Data g N)
    (f : InnerMatrixKeyGenCircuit.GTField (Generated.config g N)) (b : Fin (Generated.config g N).bq) :
    frame g N code data ((gtSourceWire g N f b).natAdd (inputLength g N)) =
      KEStatementEncoding.encodeNat (Generated.config g N).bq
        (InnerMatrixKeyGenCircuit.gtValues (Generated.config g N) (Generated.G g N code data.1)
          (Generated.t g N code data.1) f).val b := by
  simp only [frame, Fin.append_right]
  have hv := CompilerCompStatementFormat.sourceValues_lt (statementLayout g N) ((commonShape g N).w+1)
    (commonTypedStatement g N code data.1)
    (show 0 < (statementLayout g N).q from (Generated.config g N).q_pos)
    ((generated_wordWidth_fit (commonProgram g) N).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    (gtCoordinates g N f).1 (gtCoordinates g N f).2
  have hr := CompilerCompStatementFormat.resize_encodeNat _ hv b
  rw [sourceValues_generated] at hr
  unfold gtSourceWire
  split_ifs with h
  · rw [CompilerCompStatementFormat.packedInput_bit]
    simp only [CompilerCompStatementFormat.sourceBits, Equiv.symm_apply_apply, sourceValues_generated]
    simpa only [dite_eq_left h] using hr
  · rw [CompilerCompStatementFormat.packedInput_zero]
    simpa only [dite_eq_right h] using hr

/-- Static routing into the M-keygen circuit's exact original dynamic interface. -/
def keygenWire : Fin (InnerMatrixKeyGenCircuit.inputLength (Generated.config g N)) → Fin (frameWidth g N) :=
  (Sum.elim (fun fb => (gtSourceWire g N fb.1 fb.2).natAdd (inputLength g N))
    (fun p => ((keyTapeIndex (Generated.config g N) p).natAdd (commonInputLength g N)).castAdd
      (2+sourceWidth g N))) ∘ (Fintype.equivFin (InnerMatrixKeyGenCircuit.Position (Generated.config g N))).symm

theorem keygenWire_eval (code : Bits s) (data : Generated.Data g N) :
    frame g N code data ∘ keygenWire g N =
      InnerMatrixKeyGenCircuit.rawInput (Generated.config g N) (Generated.G g N code data.1)
        (Generated.t g N code data.1) data.2 := by
  funext i
  obtain ⟨p,rfl⟩ := (Fintype.equivFin (InnerMatrixKeyGenCircuit.Position (Generated.config g N))).surjective i
  cases p with
  | inl fb =>
    simp only [keygenWire, InnerMatrixKeyGenCircuit.rawInput, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    exact gtSourceWire_eval g N code data fb.1 fb.2
  | inr p =>
    simp only [keygenWire, InnerMatrixKeyGenCircuit.rawInput, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp [frame, rawInput, encodeKeyTape, keyTapeIndex]

def publicOutputWire (c : Config) (p : Fin (publicWidth c)) : Fin (InnerMatrixKeyGenCircuit.outputLength c) :=
  let fb := (Fintype.equivFin (PublicPosition c)).symm p
  InnerMatrixKeyGenCircuit.outputPublicWire c fb.1 fb.2

theorem publicOutputWire_eval (c : Config) (result : PublicKey c × (Fin c.m → Bool)) :
    InnerMatrixKeyGenCircuit.outputBits c result ∘ publicOutputWire c = encodePublic c result.1 := by
  funext p
  exact congrFun (InnerMatrixKeyGenCircuit.outputBits_public c result _) _

theorem config_n_pos : 0 < (Generated.config g N).n := Compiler.parameter_n_pos _

def publicKeyCircuit : Circuit (frameWidth g N) (publicWidth (Generated.config g N)) :=
  ((InnerMatrixKeyGenCircuit.circuit (Generated.config g N) (config_n_pos g N)).relabel (keygenWire g N)).mapOutput
    (publicOutputWire (Generated.config g N))

theorem publicKeyCircuit_eval (code : Bits s) (data : Generated.Data g N) :
    (publicKeyCircuit g N).eval (frame g N code data) =
      encodePublic (Generated.config g N) (Generated.publish g N code data) := by
  simp only [publicKeyCircuit, Circuit.eval_mapOutput, Circuit.eval_relabel, keygenWire_eval,
    InnerMatrixKeyGenCircuit.circuit_original _ (Generated.config_fits g N), publicOutputWire_eval]
  rfl

def outputLength : Nat := commonInputLength g N+publicWidth (Generated.config g N)

/-- Public output is code, every compiler tape bit, and only the public M key. -/
def outputBits (code : Bits s) (data : ConcretePublicModel.Data g N (Generated.Extra g N)) :
    Bits (outputLength g N) :=
  Fin.append (Fin.append code data.1) (encodePublic (Generated.config g N) data.2)

def circuit : Circuit (inputLength g N) (outputLength g N) :=
  (frameCircuit g N).comp
    ((Circuit.select (fun i => (i.castAdd (keyTapeWidth (Generated.config g N))).castAdd
      (2+sourceWidth g N))).fanout (publicKeyCircuit g N))

theorem circuit_eval (code : Bits s) (data : Generated.Data g N) :
    (circuit g N).eval (rawInput g N code data) =
      outputBits g N code (data.1, Generated.publish g N code data) := by
  rw [circuit, Circuit.eval_comp, frameCircuit_eval, Circuit.eval_fanout, publicKeyCircuit_eval]
  congr 1
  funext i
  simp [Circuit.eval_select, frame, rawInput]

end NuSeal.EncodedOriginalPublicGeneration
