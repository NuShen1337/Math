import Theoretical.Hierarchy.Advice.OracleAmplificationModel
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace NPOracle

/-- The query at a given position inside a block of repeated computation. -/
def repeatedIndex {copies n : Nat} (copy : Fin copies) (query : Fin n) : Fin (copies * n) :=
  finProdFinEquiv (copy, query)

theorem repeatedIndex_lt {copies n : Nat} (copy : Fin copies) {i j : Fin n} (h : i < j) :
    repeatedIndex copy i < repeatedIndex copy j := by
  change i.val + n * copy.val < j.val + n * copy.val
  exact Nat.add_lt_add_right h _

/-- Each repetition reads only the earlier answers in its own block. -/
def repeatedHistory {copies n : Nat} (i : Fin (copies * n)) (past : History i) :
    History (finProdFinEquiv.symm i).2 :=
  fun j =>
    let pair := finProdFinEquiv.symm i
    let earlier := repeatedIndex pair.1 (⟨j.val, j.isLt.trans pair.2.isLt⟩ : Fin n)
    past ⟨earlier.val, by
      have h := repeatedIndex_lt pair.1 (show (⟨j.val, j.isLt.trans pair.2.isLt⟩ : Fin n) < pair.2 from j.isLt)
      have hi : repeatedIndex pair.1 pair.2 = i := finProdFinEquiv.apply_symm_apply i
      exact hi ▸ h⟩

def repeatedSystem {copies n : Nat} (F : Fin copies → System n) : System (copies * n) :=
  fun i past => F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (repeatedHistory i past)

def repeatedTranscript {copies n : Nat} (x : Transcript (copies * n)) (copy : Fin copies) : Transcript n :=
  fun i => x (repeatedIndex copy i)

end NPOracle
