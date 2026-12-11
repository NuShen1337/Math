import Theoretical.Compiler.CompilerDescription

/-!
# Constant-branch case analysis for NAND graph construction

Lean 4.19's `Fin.lastCases` is defined by reverse induction. In executable
nondependent uses, strict evaluation computes induction values that the branch
function ignores. Nested wire-index maps can therefore do far more work than
the number of gates suggests. `lastCasesDirect` uses a single comparison and
calls at most one branch. Its equality theorem is kernel checked.
-/
namespace NuSeal.NandConstruction

/-- Nondependent last-index case analysis by one explicit comparison. -/
def lastCasesDirect {n : Nat} {α : Sort u} (last : α) (cast : Fin n → α)
    (i : Fin (n + 1)) : α :=
  if h : i.val < n then cast ⟨i.val, h⟩ else last

@[simp] theorem lastCasesDirect_last {n : Nat} {α : Sort u}
    (last : α) (cast : Fin n → α) :
    lastCasesDirect last cast (Fin.last n) = last := by
  simp [lastCasesDirect]

@[simp] theorem lastCasesDirect_castSucc {n : Nat} {α : Sort u}
    (last : α) (cast : Fin n → α) (i : Fin n) :
    lastCasesDirect last cast i.castSucc = cast i := by
  simp [lastCasesDirect, i.isLt]

/-- Exact function equality; no assumption about the branch results is needed. -/
theorem lastCasesDirect_eq_lastCases {n : Nat} {α : Sort u}
    (last : α) (cast : Fin n → α) :
    lastCasesDirect last cast = Fin.lastCases (motive := fun _ => α) last cast := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

end NuSeal.NandConstruction
