import Theoretical.Compiler.CompilerSignedPayloadWitness

set_option backward.isDefEq.respectTransparency false

/-!
# One descriptor-independent extraction circuit

The extraction layout reads only positive input-wire positions. Pin values
change acceptance but do not change those positions or the generated public
parameters. Consequently a circuit compiled before the descriptor is sampled
can implement the original extraction function for every descriptor.
-/
set_option maxHeartbeats 200000
noncomputable section
namespace NuSeal.CompilerSignedPayload
open Compiler CompilerMixing SourceEncoding NandArithmetic

theorem inputColumn_layout_val {n m : Nat} (p : PinnedProgram n m) (N : Nat) (i : Fin n) :
    (p.generatedColumnLayout N (generatedInputColumn p N i)).val = (p.program.inputWire i).val := by
  rfl

/-- Degree-zero scalar coordinate of one column in the original flat layout. -/
def flatZeroIndex (par : Parameters) (j : Fin par.width) : Fin par.coefficientCount :=
  finCongr (Nat.mul_comm _ _) (finProdFinEquiv (j, (0 : Fin 256)))

/-- A numerical presentation of exactly the same decoded extraction coordinate.
The out-of-range branch is unused by every actual input-wire position. -/
def numericExtract (par : Parameters) (tape : List Bool)
    (ω : KEWitnessEncoding.Witness par.coefficientCount par.radius) (position : Nat) : Bool :=
  if h : position < par.width then
    let ww := Nat.clog 2 par.q + 2 * par.n
    let tw := Nat.clog 2 (par.width + 1) + 2 * par.n
    let j := (tapePermutation tape par.identityRows par.fillerColumns par.k par.width ww tw).symm ⟨position,h⟩
    decide (signAction (tapeSigns tape par.identityRows par.fillerColumns par.k par.width ww tw j)
      (KEWitnessEncoding.decode par.radius ω (flatZeroIndex par j)) = 1)
  else false

theorem rawScalarExt_numeric {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (tape : List Bool)
    (ω : KEWitnessEncoding.Witness (p.compilerParameters N).coefficientCount
      (p.compilerParameters N).radius) (i : Fin n) :
    p.RawScalarExt N tape
      (KEWitnessEncoding.unflattenAnswer p N (KEWitnessEncoding.decode (p.compilerParameters N).radius ω)) i =
      numericExtract (p.compilerParameters N) tape ω (p.program.inputWire i).val := by
  rw [rawScalarExt_coordinate]
  have hi : (p.program.inputWire i).val < (p.compilerParameters N).width := by
    rw [← inputColumn_layout_val p N i]
    exact (p.generatedColumnLayout N (generatedInputColumn p N i)).isLt
  rw [numericExtract, dite_eq_left hi]
  have hc : (⟨(p.program.inputWire i).val, hi⟩ : Fin (p.compilerParameters N).width) =
      p.generatedColumnLayout N (generatedInputColumn p N i) := by
    apply Fin.ext
    exact (inputColumn_layout_val p N i).symm
  rw [hc]
  unfold PinnedProgram.rawSigns KEWitnessEncoding.unflattenAnswer
  rw [CompilerTagCircuit.rawPermutation_inverse_layout]
  have hj : KEWitnessEncoding.scalarColumnLayout p N
      ((p.rawPermutation N tape).symm (generatedInputColumn p N i), (0 : Fin 256)) =
      flatZeroIndex (p.compilerParameters N)
        ((tapePermutation tape (p.compilerParameters N).identityRows
          (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
          (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)).symm
            (p.generatedColumnLayout N (generatedInputColumn p N i))) := by
    apply Fin.ext
    simp [KEWitnessEncoding.scalarColumnLayout, flatZeroIndex, finProdFinEquiv,
      CompilerTagCircuit.rawPermutation_inverse_layout]
  rw [hj]
  rfl


theorem numericExtract_cast (par other : Parameters) (h : par = other) (tape : List Bool)
    (ω : KEWitnessEncoding.Witness other.coefficientCount other.radius) (position : Nat) :
    numericExtract par tape
      (fun i => ω (Fin.cast (congrArg
        (fun q => KEWitnessEncoding.witnessLength q.coefficientCount q.radius) h) i)) position =
      numericExtract other tape ω position := by
  cases h
  rfl


/-- Only descriptor-independent parameters and fixed graph input positions occur. -/
theorem compiled_extract_numeric {s a m : Nat} (g : EvaluatorGraph s a m)
    (N : Nat) (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) (i : Fin a) :
    CompiledPublicData.extract g N code tape ω i =
      numericExtract (CompiledPublicData.parameters g N) (List.ofFn tape) ω
        (g.program.inputWire (secretSlot i)).val := by
  unfold CompiledPublicData.extract EvaluatorGraph.ScalarExt secretInputs
  rw [KEWitnessEncoding.generatedDecode, rawScalarExt_numeric]
  unfold CompiledPublicData.toGenerated
  convert numericExtract_cast ((g.pinned code).compilerParameters N)
    (CompiledPublicData.parameters g N) (CompiledPublicData.parameters_eq g N code)
    (List.ofFn tape) ω (g.program.inputWire (secretSlot i)).val using 1
  rfl


theorem compiled_extract_code_independent {s a m : Nat} (g : EvaluatorGraph s a m)
    (N : Nat) (code other : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    CompiledPublicData.extract g N code tape ω = CompiledPublicData.extract g N other tape ω := by
  funext i
  rw [compiled_extract_numeric, compiled_extract_numeric]

/-- One concrete circuit chosen before any public descriptor is sampled.
No descriptor pin values occur in its input, compiled literals, or control. -/
def commonExtractionCircuit {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat) :
    Circuit (compiledInputLength g N) a := compiledExtractionCircuit g (fun _ => false) N

/-- This same fixed circuit implements every random public descriptor's original
extractor, including arbitrary public tapes and every raw guarded witness. -/
theorem commonExtractionCircuit_eval {s a m : Nat} (g : EvaluatorGraph s a m) (N : Nat)
    (code : Fin s → Bool) (tape : CompiledPublicData.Tape g N)
    (ω : CompiledPublicData.Witness g N) :
    (commonExtractionCircuit g N).eval (Fin.append tape ω) =
      CompiledPublicData.extract g N code tape ω := by
  rw [commonExtractionCircuit, compiledExtractionCircuit_eval]
  exact compiled_extract_code_independent g N _ code tape ω

end NuSeal.CompilerSignedPayload
