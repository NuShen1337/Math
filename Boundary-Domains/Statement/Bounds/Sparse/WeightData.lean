import Statement.Bounds.Sparse.Graph
import Statement.Bounds.Geometry.WorstData

/-! # An actual label for each copy, and one vertex for an empty row -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

abbrev Label (k : ℕ) := Σ _ : Fin k, CopyIndex k

def row (w : Fin k → Fin k → ℕ) (i : Fin k) :=
  if (copies w i).Nonempty then copies w i else {⟨i,0⟩}

def labels (w : Fin k → Fin k → ℕ) : Finset (Label k) := univ.sigma (row w)

def mate (x : Label k) : Label k := ⟨x.2.1,⟨x.1,x.2.2⟩⟩

def matched (x : Label k) : Finset (Label k) := {x,mate x}

def linked (S : Finset (CopyIndex k × CopyIndex k)) (a : CopyIndex k) :=
  (S.filter (fun e => e.1 = a)).image Prod.snd ∪
    (S.filter (fun e => e.2 = a)).image Prod.fst

def adjacent (T : Fin k → Finset (CopyIndex k × CopyIndex k)) (x : Label k) :=
  (insert (mate x) ((linked (T x.1) x.2).image (fun a => (⟨x.1,a⟩ : Label k)))).erase x

def window (t ε : ℝ) := if ε = 0 then t else min t (1/ε)

end BoundaryDomains.Bounds.Weighted
