import Statement.Inverse.ArenaTransfer.ContestData

/-! # A label for each question and answer, ordered first by question -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

def entry (x : Fin m) (a : Fin n) : Fin (m*n) :=
  finProdFinEquiv (x,a)

def source (i : Fin (m*n)) : Fin m :=
  (finProdFinEquiv.symm i).1

def response (i : Fin (m*n)) : Fin n :=
  (finProdFinEquiv.symm i).2

/-- Each supported rejecting direction contributes exactly one test.
For disjoint question lists no diagonal question pair has positive weight. -/
def expandedGame (G : Arena m n) : Game (m*n) m where
  owner := source
  cross := univ.filter (fun a : Fin (m*n) × Fin (m*n) =>
    source a.1 ≠ source a.2 ∧
    G.rejects (source a.1) (source a.2) (response a.1) (response a.2))
  diff := fun _ h => (mem_filter.mp h).2.1

def expandContest (G : Arena m n) : Contest where
  labels := m*n
  questions := m
  game := expandedGame G
  nonempty := Nat.mul_pos G.questions G.answers

def contestSeries (H : Games) (f : ℕ → ℕ) (i : ℕ) : Contest :=
  expandContest (H.arena (f i))

def rowEntries (g : Fin (m*n) → Square d) : Strategy m n d :=
  fun x a => g (entry x a)

def labelEntries (M : Strategy m n d) (i : Fin (m*n)) : Square d :=
  M (source i) (response i)

def onSupport (U : Matrix (Fin d) (Fin k) ℂ) (M : Strategy m n d) : Strategy m n k :=
  fun x a => Uᴴ * M x a * U

end BoundaryDomains.Controller
