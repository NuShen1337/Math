import Theoretical.Compiler.CompilerGenerated
import Theoretical.Compiler.CompilerLayout
import Theoretical.Compiler.CompilerTape

/-!
# Generated original compiler on an actual public bit tape

Every public choice is parsed in the original order: row/column/coefficient
words for Z, cyclic row-shear scalars, selection-sort tags, then sorted-position
signs. The finite layouts are explicit sums/products, and the original numeric
generator discharges every capacity and no-wrap inequality.
-/
namespace NuSeal.Compiler
open RingEncoding CompilerMixing CompilerMatrix

noncomputable def PinnedProgram.generatedRowLayout {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) : p.GeneratedRow N ≃ Fin (p.compilerParameters N).k :=
  (p.rowLayout (p.compilerParameters N).radius (p.compilerParameters N).identityRows).trans
    (finCongr ((p.rowSlots_card _ _).symm.trans (p.generated_row_card N)))

noncomputable def PinnedProgram.generatedColumnLayout {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) : p.GeneratedColumn N ≃ Fin (p.compilerParameters N).width :=
  (p.columnLayout (p.compilerParameters N).radius (p.compilerParameters N).identityRows
    (p.compilerParameters N).fillerColumns).trans
      (finCongr ((p.columnSlots_card _ _ _).symm.trans (p.generated_column_card N)))

/-- Original W_c, with exact ceiling logarithm. -/
noncomputable def PinnedProgram.wordWidth {n m : Nat} (p : PinnedProgram n m) (N : Nat) : Nat :=
  Nat.clog 2 (p.compilerParameters N).q + 2 * (p.compilerParameters N).n

/-- Original B_tag. -/
noncomputable def PinnedProgram.tagWidth {n m : Nat} (p : PinnedProgram n m) (N : Nat) : Nat :=
  Nat.clog 2 ((p.compilerParameters N).width + 1) + 2 * (p.compilerParameters N).n

noncomputable def PinnedProgram.rawTapeLength {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) : Nat :=
  publicTapeLength (p.compilerParameters N).identityRows (p.compilerParameters N).fillerColumns
    (p.compilerParameters N).k (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)

/-- All W-bit words are reduced by the actual ZMod/quotient encoding. -/
noncomputable def PinnedProgram.rawZ {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N) (Rq (p.compilerParameters N).q 256) :=
  fun i j => encode (by decide) (fun k =>
    (readWord bits (fillerWordOffset (p.compilerParameters N).fillerColumns
      (p.wordWidth N) i.val j.val k.val) (p.wordWidth N) : Int))

theorem PinnedProgram.generated_rows_gt_one {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) : 1 < (p.compilerParameters N).k := by
  have h := parameter_k_min (p.compilerParameters N)
  omega

/-- Exactly k_c successive cyclic row additions in their prescribed order.
The source scalar is an arbitrary constant residue; it need not be a unit. -/
noncomputable def PinnedProgram.rawRowSteps {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)) :=
  List.ofFn (fun i : Fin (p.compilerParameters N).k =>
    { target := (p.generatedRowLayout N).symm i
      source := (p.generatedRowLayout N).symm (cyclicNext (p.generated_rows_gt_one N) i)
      coeff := (readWord bits (rowWordOffset (p.compilerParameters N).identityRows
        (p.compilerParameters N).fillerColumns (p.wordWidth N) i.val) (p.wordWidth N) :
          Rq (p.compilerParameters N).q 256)
      distinct := fun h => cyclicNext_ne (p.generated_rows_gt_one N) i
        ((p.generatedRowLayout N).symm.injective h) })

theorem PinnedProgram.rawRowSteps_length {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    (p.rawRowSteps N bits).length = (p.compilerParameters N).k := by
  simp [rawRowSteps]

/-- All raw tags, including collisions, produce the original selection-sort permutation. -/
noncomputable def PinnedProgram.rawPermutation {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) : Equiv.Perm (p.GeneratedColumn N) :=
  (p.generatedColumnLayout N).trans
    ((tapePermutation bits (p.compilerParameters N).identityRows
      (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
      (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N)).trans
        (p.generatedColumnLayout N).symm)

noncomputable def PinnedProgram.rawSigns {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) : p.GeneratedColumn N → Bool :=
  fun j => tapeSigns bits (p.compilerParameters N).identityRows
    (p.compilerParameters N).fillerColumns (p.compilerParameters N).k
    (p.compilerParameters N).width (p.wordWidth N) (p.tagWidth N) (p.generatedColumnLayout N j)

/-- Public compiler output is a function of the graph, index, and public tape. -/
noncomputable def PinnedProgram.RawMatrix {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    Matrix (p.GeneratedRow N) (p.GeneratedColumn N) (Rq (p.compilerParameters N).q 256) :=
  p.generatedMatrix N (p.rawZ N bits) (p.rawRowSteps N bits)
    (p.rawPermutation N bits) (p.rawSigns N bits)

noncomputable def PinnedProgram.RawTarget {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    p.GeneratedRow N → Rq (p.compilerParameters N).q 256 :=
  p.generatedTarget N (p.rawRowSteps N bits)

def PinnedProgram.RawComp {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (z : p.GeneratedAnswer N) : Prop :=
  EncodedShortRelation (by decide) (p.compilerParameters N).radius
    (p.RawMatrix N bits) (p.RawTarget N bits) z

noncomputable def PinnedProgram.RawFwd {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (x : Fin n → Bool) :
    p.GeneratedAnswer N :=
  p.GeneratedFwd N (p.rawPermutation N bits) (p.rawSigns N bits) x

noncomputable def PinnedProgram.RawExt {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (z : p.GeneratedAnswer N) : Fin n → Bool :=
  p.GeneratedExt N (p.rawPermutation N bits) (p.rawSigns N bits) z

/-- Completeness holds on every public raw tape without rejection or resampling. -/
theorem PinnedProgram.RawFwd_complete {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool)
    (x : Fin n → Bool) (hx : p.Accepts x) :
    p.RawComp N bits (p.RawFwd N bits x) :=
  p.GeneratedFwd_complete N (p.rawZ N bits) (p.rawRowSteps N bits)
    (p.rawPermutation N bits) (p.rawSigns N bits) x hx

/-- Every short integer answer on every public tape is extracted, not only
honest forward answers. Numeric and norm-fill obligations are all discharged. -/
theorem PinnedProgram.raw_every_answer_Ext {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool)
    (z : p.GeneratedAnswer N) (hz : p.RawComp N bits z) : p.Accepts (p.RawExt N bits z) :=
  p.generated_every_answer_Ext N (p.rawZ N bits) (p.rawRowSteps N bits)
    (p.rawPermutation N bits) (p.rawSigns N bits) z hz

theorem PinnedProgram.RawExt_RawFwd {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) (x : Fin n → Bool) :
    p.RawExt N bits (p.RawFwd N bits x) = x :=
  p.GeneratedExt_GeneratedFwd N (p.rawPermutation N bits) (p.rawSigns N bits) x

/-- Final all-coefficient quotient-matrix statement for actual parsed raw tape. -/
theorem PinnedProgram.raw_matrix_equation_iff_accepts {n m : Nat}
    (p : PinnedProgram n m) (N : Nat) (bits : List Bool) :
    (∃ z : p.GeneratedAnswer N,
      (p.RawMatrix N bits).mulVec (fun j => encode (by decide) (z j)) = p.RawTarget N bits ∧
      coefficientNormSq z ≤ ((p.compilerParameters N).radius : Int) ^ 2) ↔
      ∃ x, p.Accepts x :=
  p.generated_matrix_equation_iff_accepts N (p.rawZ N bits) (p.rawRowSteps N bits)
    (p.rawPermutation N bits) (p.rawSigns N bits)

end NuSeal.Compiler
