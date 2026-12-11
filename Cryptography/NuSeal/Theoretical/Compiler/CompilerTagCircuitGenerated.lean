import Theoretical.Compiler.CompilerTagCircuitRawResources
import Theoretical.Compiler.CompilerRawTape

set_option backward.isDefEq.respectTransparency false

/-!
# Original generated-layout interface for inverse-tag circuits

This specialization uses the actual `PinnedProgram.rawTapeLength`, generated
column layout, raw permutation, and sorted-position sign indexing. It exposes
the exact index needed by `signedUnpermute`. Payload selection/negation and the
rest of `RawScalarExt` still require their own machine realization.
-/
namespace NuSeal.CompilerTagCircuit
open Compiler NandArithmetic Turing Computability CompilerMixing

/-- Exact conjugation of the original inverse by its original column layout. -/
theorem rawPermutation_inverse_layout {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : List Bool) (i : p.GeneratedColumn N) :
    p.generatedColumnLayout N ((p.rawPermutation N bits).symm i) =
      (tapePermutation bits (p.compilerParameters N).identityRows
        (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
        (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)).symm
          (p.generatedColumnLayout N i) := by
  simp [PinnedProgram.rawPermutation]

/-- The one-word inverse circuit at the original generated public parameters. -/
noncomputable def generatedRankCircuit {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) : Circuit (p.rawTapeLength N) (p.compilerParameters N).width :=
  tapeRankCircuit (p.compilerParameters N).identityRows
    (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
    (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N) (p.generatedColumnLayout N i)

/-- Its numerical output is exactly the sorted position of the original column. -/
theorem generatedRankCircuit_inverse {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (bits : Fin (p.rawTapeLength N) → Bool) :
    wordValue ((generatedRankCircuit p N i).eval bits) =
      (p.generatedColumnLayout N ((p.rawPermutation N (List.ofFn bits)).symm i)).val := by
  rw [generatedRankCircuit, tapeRankCircuit_inverse, rawPermutation_inverse_layout]

theorem generatedRankCircuit_value_lt {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (bits : Fin (p.rawTapeLength N) → Bool) :
    wordValue ((generatedRankCircuit p N i).eval bits) < (p.compilerParameters N).width := by
  rw [generatedRankCircuit_inverse]
  exact (p.generatedColumnLayout N ((p.rawPermutation N (List.ofFn bits)).symm i)).isLt

/-- Decode only the proven finite position, without any modulo operation. -/
noncomputable def generatedInversePosition {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (bits : Fin (p.rawTapeLength N) → Bool) : Fin (p.compilerParameters N).width :=
  ⟨wordValue ((generatedRankCircuit p N i).eval bits), generatedRankCircuit_value_lt p N i bits⟩

theorem generatedInversePosition_eq {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (bits : Fin (p.rawTapeLength N) → Bool) :
    generatedInversePosition p N i bits =
      p.generatedColumnLayout N ((p.rawPermutation N (List.ofFn bits)).symm i) := by
  apply Fin.ext
  exact generatedRankCircuit_inverse p N i bits

/-- The same computed position indexes both the sorted payload and its sign.
This is a semantic interface; this theorem does not charge these remaining
payload operations as one machine transition. -/
theorem signedUnpermute_generatedInversePosition {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : Fin (p.rawTapeLength N) → Bool)
    {M : Type*} [Neg M] (v : p.GeneratedColumn N → M) (i : p.GeneratedColumn N) :
    signedUnpermute (p.rawPermutation N (List.ofFn bits)) (p.rawSigns N (List.ofFn bits)) v i =
      signAction
        (tapeSigns (List.ofFn bits) (p.compilerParameters N).identityRows
          (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
          (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)
          (generatedInversePosition p N i bits))
        (v ((p.generatedColumnLayout N).symm (generatedInversePosition p N i bits))) := by
  rw [generatedInversePosition_eq]
  simp only [Equiv.symm_apply_apply, signedUnpermute, PinnedProgram.rawSigns]

/-- The all-column circuit has exactly the original raw tape as its input. -/
noncomputable def generatedRanksCircuit {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    Circuit (p.rawTapeLength N) ((p.compilerParameters N).width * (p.compilerParameters N).width) :=
  tapeRanksCircuit (p.compilerParameters N).identityRows
    (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
    (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)

theorem generatedRanksCircuit_word {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (i : p.GeneratedColumn N) (bits : Fin (p.rawTapeLength N) → Bool) :
    wordValue (fun bit : Fin (p.compilerParameters N).width =>
      (generatedRanksCircuit p N).eval bits (finProdFinEquiv (p.generatedColumnLayout N i, bit))) =
        (p.generatedColumnLayout N ((p.rawPermutation N (List.ofFn bits)).symm i)).val := by
  rw [generatedRanksCircuit, tapeRanksCircuit_word, rawPermutation_inverse_layout]

/-- Canonical inverse-position bits, stated literally using `rawPermutation`
and its original generated-column layout. -/
noncomputable def generatedAllInverseBits {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : Fin (p.rawTapeLength N) → Bool) :
    Fin ((p.compilerParameters N).width * (p.compilerParameters N).width) → Bool :=
  fun pair => KEStatementEncoding.encodeNat (p.compilerParameters N).width
    (p.generatedColumnLayout N ((p.rawPermutation N (List.ofFn bits)).symm
      ((p.generatedColumnLayout N).symm (finProdFinEquiv.symm pair).1))).val
        (finProdFinEquiv.symm pair).2

theorem generatedAllInverseBits_eq_tape {n m : Nat} (p : PinnedProgram n m) (N : Nat) :
    generatedAllInverseBits p N =
      tapeAllInverseBits (p.compilerParameters N).identityRows
        (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
        (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N) := by
  funext bits pair
  unfold generatedAllInverseBits tapeAllInverseBits tapeInverseBits
  rw [rawPermutation_inverse_layout, Equiv.apply_symm_apply]

theorem generatedRanksCircuit_eval {n m : Nat} (p : PinnedProgram n m) (N : Nat)
    (bits : Fin (p.rawTapeLength N) → Bool) :
    (generatedRanksCircuit p N).eval bits = generatedAllInverseBits p N bits := by
  rw [generatedRanksCircuit, tapeRanksCircuit_eval, generatedAllInverseBits_eq_tape]

/-- The actual original raw permutation's inverse-position bits have an
ordinary-input TM2 certificate with the common raw-length time polynomial.
The public original parameters and layout remain fixed compiled data. -/
noncomputable def generatedAllInverseComputableInRawPolyTime {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) :
    TM2ComputableInPolyTime (NandTM2.vectorEncoding (p.rawTapeLength N)).encode
      (NandTM2.vectorEncoding ((p.compilerParameters N).width * (p.compilerParameters N).width)).encode
      (generatedAllInverseBits p N) := by
  rw [generatedAllInverseBits_eq_tape]
  exact tapeAllInverseComputableInRawPolyTime (p.compilerParameters N).identityRows
    (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
    (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)

end NuSeal.CompilerTagCircuit
