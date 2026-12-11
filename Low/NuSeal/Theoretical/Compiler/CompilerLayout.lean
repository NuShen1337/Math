import Theoretical.Compiler.CompilerFull

/-!
# Explicit finite index layouts for the original compiler

These equivalences are built from sums/products and explicit Boolean indices.
They do not invoke a choice of enumeration for an arbitrary finite type.
-/
namespace NuSeal.Compiler
open CompilerMatrix

/-- `false` is slack bit zero, `true` slack bit one. -/
def boolFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = 1
    · simp [h]
    · have hi : i.val = 0 := by have := i.isLt; omega
      simp [hi]

/-- Wire variables, then the low/high slack pair of each clause. -/
def PinnedProgram.variableLayout {n m : Nat} (p : PinnedProgram n m) :
    p.Variable ≃ Fin p.booleanCount :=
  ((Equiv.sumCongr (Equiv.refl (Fin m))
    ((Equiv.prodCongr (Equiv.refl p.ClauseIndex) boolFinTwo).trans finProdFinEquiv)).trans
      finSumFinEquiv).trans (finCongr (by unfold booleanCount; omega))

def PinnedProgram.rowSlots {n m : Nat} (p : PinnedProgram n m) (B a : Nat) : Nat :=
  p.booleanCount + ((pinList (p.pinRemainder B)).length + p.clauses.length) + a

def PinnedProgram.columnSlots {n m : Nat} (p : PinnedProgram n m) (B a b : Nat) : Nat :=
  p.booleanCount + (p.booleanCount + (pinList (p.pinRemainder B)).length) + (a + b)

/-- Pair rows, norm-pin rows, clause rows, and identity-filler rows. -/
def PinnedProgram.rowLayout {n m : Nat} (p : PinnedProgram n m) (B a : Nat) :
    p.MatrixRow B (Fin a) ≃ Fin (p.rowSlots B a) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr p.variableLayout finSumFinEquiv).trans finSumFinEquiv)
    (Equiv.refl (Fin a))).trans finSumFinEquiv

/-- Positive tracks, complement tracks, norm pins, identity and free filler. -/
def PinnedProgram.columnLayout {n m : Nat} (p : PinnedProgram n m) (B a b : Nat) :
    p.MatrixColumn B (Fin a) (Fin b) ≃ Fin (p.columnSlots B a b) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr p.variableLayout
      ((Equiv.sumCongr p.variableLayout (Equiv.refl (p.PinIndex B))).trans finSumFinEquiv)).trans
        finSumFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv

theorem PinnedProgram.rowSlots_card {n m : Nat} (p : PinnedProgram n m) (B a : Nat) :
    Fintype.card (p.MatrixRow B (Fin a)) = p.rowSlots B a :=
  (Fintype.card_congr (p.rowLayout B a)).trans (Fintype.card_fin _)

theorem PinnedProgram.columnSlots_card {n m : Nat} (p : PinnedProgram n m) (B a b : Nat) :
    Fintype.card (p.MatrixColumn B (Fin a) (Fin b)) = p.columnSlots B a b :=
  (Fintype.card_congr (p.columnLayout B a b)).trans (Fintype.card_fin _)

end NuSeal.Compiler
