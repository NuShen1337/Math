import Theoretical.Encryption.Encoded.EncodedOriginalPayloadPublic
import Theoretical.Compiler.CompilerCompCircuitAssembleStatement
import Theoretical.Circuits.InnerMatrixKeyGenTM2Resources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Exact original compiler statement and a bijective complete key tape

Only bit coordinates are rearranged. The compiler and M tapes retain every
original fair bit; neither residues nor fixed-weight ranks are idealized.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPublicGeneration
open InnerMatrixScheme EncodedOriginalPayload CompilerCompCircuit CompilerCompAssembly
open FiniteRealLaw NandArithmetic

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

theorem cast_parameterStatement {p p' : Compiler.Parameters} (h : p = p')
    (cs : Fin p.c → Compiler.Clause (Fin p.v))
    (cs' : Fin p'.c → Compiler.Clause (Fin p'.v)) (hc : HEq cs cs') (bits : List Bool) :
    castStatement h (parameterStatement p cs bits) = parameterStatement p' cs' bits := by
  cases h
  cases hc
  rfl

/-- The dynamic source's exact original statement, including numerical transports. -/
theorem commonTypedStatement_generated (code : Bits s) (tape : Generated.CompilerTape g N) :
    commonTypedStatement g N code tape = Generated.statement g N code tape := by
  rw [commonTypedStatement_eq_parameter]
  unfold Generated.statement KEWitnessEncoding.generatedStatement
  rw [← parameterStatement_original]
  symm
  apply cast_parameterStatement
  exact (precompose_fin_cast_heq (commonClauseLength g code) (g.pinned code).clauseTable).symm

abbrev KeyTapePosition (c : Config) :=
  ((Fin c.n × Fin c.m) × Fin c.residueWidth) ⊕ Fin c.rankWidth

def keyTapeWidth (c : Config) := Fintype.card (KeyTapePosition c)
def keyTapeIndex (c : Config) : KeyTapePosition c → Fin (keyTapeWidth c) := Fintype.equivFin _

def encodeKeyTape (c : Config) (tape : KeyTape c) : Bits (keyTapeWidth c) :=
  (Sum.elim (fun ijb => tape.1 ijb.1.1 ijb.1.2 ijb.2) tape.2) ∘
    (Fintype.equivFin (KeyTapePosition c)).symm

def decodeKeyTape (c : Config) (bits : Bits (keyTapeWidth c)) : KeyTape c :=
  ((fun i j b => bits (keyTapeIndex c (.inl ((i,j),b)))),
    fun b => bits (keyTapeIndex c (.inr b)))

@[simp] theorem decodeKeyTape_encode (c : Config) (tape : KeyTape c) :
    decodeKeyTape c (encodeKeyTape c tape) = tape := by
  simp [decodeKeyTape, encodeKeyTape, keyTapeIndex]

@[simp] theorem encodeKeyTape_decode (c : Config) (bits : Bits (keyTapeWidth c)) :
    encodeKeyTape c (decodeKeyTape c bits) = bits := by
  funext i
  obtain ⟨p,rfl⟩ := (Fintype.equivFin (KeyTapePosition c)).surjective i
  cases p <;> simp [encodeKeyTape, decodeKeyTape, keyTapeIndex]

def keyTapeEquiv (c : Config) : Bits (keyTapeWidth c) ≃ KeyTape c where
  toFun := decodeKeyTape c
  invFun := encodeKeyTape c
  left_inv := encodeKeyTape_decode c
  right_inv := decodeKeyTape_encode c

theorem keyTape_uniform (c : Config) :
    (uniform (Bits (keyTapeWidth c))).map (decodeKeyTape c) = uniform (KeyTape c) :=
  uniform_map_equiv (keyTapeEquiv c)

def tapeWidth : Nat := CompiledPublicData.tapeLength g N + keyTapeWidth (Generated.config g N)

def encodeTape (data : Generated.Data g N) : Bits (tapeWidth g N) :=
  Fin.append data.1 (encodeKeyTape (Generated.config g N) data.2)

def decodeTape (bits : Bits (tapeWidth g N)) : Generated.Data g N :=
  ((fun i => bits (i.castAdd (keyTapeWidth (Generated.config g N)))),
    decodeKeyTape (Generated.config g N)
      (fun i => bits (i.natAdd (CompiledPublicData.tapeLength g N))))

@[simp] theorem decodeTape_encode (data : Generated.Data g N) :
    decodeTape g N (encodeTape g N data) = data := by
  simp [decodeTape, encodeTape]

@[simp] theorem encodeTape_decode (bits : Bits (tapeWidth g N)) :
    encodeTape g N (decodeTape g N bits) = bits := by
  simp only [encodeTape, decodeTape, encodeKeyTape_decode]
  funext i
  exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i

def tapeEquiv : Bits (tapeWidth g N) ≃ Generated.Data g N where
  toFun := decodeTape g N
  invFun := encodeTape g N
  left_inv := encodeTape_decode g N
  right_inv := decodeTape_encode g N

/-- The single input word is exactly the full original independent tape law. -/
theorem tape_uniform :
    (uniform (Bits (tapeWidth g N))).map (decodeTape g N) = uniform (Generated.Data g N) :=
  uniform_map_equiv (tapeEquiv g N)

theorem keyTapeWidth_eq (c : Config) :
    keyTapeWidth c = c.n*c.m*c.residueWidth+c.rankWidth := by
  simp [keyTapeWidth, KeyTapePosition]

end NuSeal.EncodedOriginalPublicGeneration
