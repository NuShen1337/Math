import Theoretical.Compiler.CompilerCanonical
import Theoretical.Compiler.CompilerGenerated
import Theoretical.Compiler.EveryAnswerInterface

/-! # A bijective compiler for arbitrary pinned NAND predicates

All public mixing tapes and all integer coefficients are retained. The
canonical inverse is proved from the actual matrix relation and then exported
through the reusable every-answer interface.
-/
namespace NuSeal.Compiler
open RingEncoding CompilerMixing CompilerMatrix EveryAnswer

theorem PinnedProgram.MatrixFwd_MatrixExt {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) (z : p.MatrixAnswer B U W)
    (hz : p.MatrixComp B Z steps pi signs z) :
    p.MatrixFwd B U W pi signs (p.MatrixExt B pi signs z) = z := by
  have h := p.Fwd_Ext B q hB hq hq4
    (vectorAnswer (signedUnpermute pi signs z)) (p.MatrixComp_to_Comp B Z steps pi signs z hz)
  unfold MatrixFwd MatrixExt
  rw [h, answerVector_vectorAnswer, signedPermute_signedUnpermute]

/-- No abstract compiler-correctness field is assumed: all interface laws are
derived from the concrete pinned NAND matrix and exact norm budget. -/
def PinnedProgram.exactMatrixCompiler {n m q : Nat} [Fact (1 < q)]
    (p : PinnedProgram n m) (B : Nat) {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U]
    (hB : p.booleanCount ≤ B ^ 2) (hq : 2 * B + 1 < q) (hq4 : 4 < q)
    (Z : Matrix U W (Rq q 256))
    (steps : List (RowShearStep (Rq q 256) (p.MatrixRow B U)))
    (pi : Equiv.Perm (p.MatrixColumn B U W))
    (signs : p.MatrixColumn B U W → Bool) :
    ExactCompiler p.Accepts (p.MatrixComp B Z steps pi signs) where
  forward := p.MatrixFwd B U W pi signs
  extract := p.MatrixExt B pi signs
  complete x hx := p.MatrixFwd_complete B Z steps pi signs x hx hB
  sound z hz := p.matrix_every_answer_Ext B hB hq hq4 Z steps pi signs z hz
  extract_forward := p.MatrixExt_MatrixFwd B U W pi signs
  forward_extract z hz := p.MatrixFwd_MatrixExt B hB hq hq4 Z steps pi signs z hz

/-- Generated parameters discharge all radius/no-wrap side conditions. -/
noncomputable def PinnedProgram.exactGeneratedCompiler {n m : Nat}
    (p : PinnedProgram n m) (N : Nat)
    (Z : Matrix (p.GeneratedIdentity N) (p.GeneratedFiller N)
      (Rq (p.compilerParameters N).q 256))
    (steps : List (RowShearStep (Rq (p.compilerParameters N).q 256) (p.GeneratedRow N)))
    (pi : Equiv.Perm (p.GeneratedColumn N)) (signs : p.GeneratedColumn N → Bool) :
    ExactCompiler p.Accepts (p.GeneratedComp N Z steps pi signs) :=
  p.exactMatrixCompiler (p.compilerParameters N).radius
    (Nat.le_of_lt (parameter_boolean_lt_radius_sq (p.compilerParameters N)))
    (parameter_noWrap (p.compilerParameters N)).1 (parameter_noWrap (p.compilerParameters N)).2
    Z steps pi signs

end NuSeal.Compiler
