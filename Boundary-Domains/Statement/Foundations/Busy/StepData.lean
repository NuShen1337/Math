import Statement.Foundations.Oracle.JumpData
import Mathlib.Data.Nat.Size
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-! # Physical step counts and busy beaver maxima -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

/-- A step at zero-based position t runs the fuel-t test. At the first success
the machine changes to its output state and writes one symbol per step. -/
def Finishes (e t : ℕ) : Prop :=
  ∃ j < t, finiteRun e j = some (t - (j+1)) ∧ ∀ i < j, ¬seen e i

def elapsed (e : ℕ) : ℕ := sInf {t : ℕ | Finishes e t}

def length (e : ℕ) : ℕ := e.size

def BB (k : ℕ) : ℕ :=
  max 1 ((Finset.range (2^k)).sup elapsed)

end BoundaryDomains.Effective
