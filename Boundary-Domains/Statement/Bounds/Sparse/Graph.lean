import Statement.Bounds.Geometry.Definitions

/-! # The finite hypotheses behind the scalar Poincaré inequality -/

noncomputable section
namespace BoundaryDomains.Bounds

open scoped Classical
variable {ι : Type*}

/-- Characteristic function taking real values. -/
def mark (U : Finset ι) (i : ι) : ℝ := if i ∈ U then 1 else 0

/-- One orientation of each test suffices. The sums count incidences and
cut edges, so all assumptions can be checked on finite sets. -/
structure Expansion (S : Finset ι) (T : Finset (ι × ι)) (h D : ℝ) : Prop where
  positive : 0 < h
  nonnegative : 0 ≤ D
  endpoints : ∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S
  degree : ∀ i ∈ S, (∑ e ∈ T, (mark {e.1} i + mark {e.2} i)) ≤ D
  boundary : ∀ U ⊆ S, 2 * U.card ≤ S.card →
    h * U.card ≤ ∑ e ∈ T, |mark U e.1 - mark U e.2|

/-- A weighted port keeps the partner label and the copy number. -/
abbrev CopyIndex (k : ℕ) := Σ _ : Fin k, ℕ

def copies {k : ℕ} (w : Fin k → Fin k → ℕ) (i : Fin k) : Finset (CopyIndex k) :=
  Finset.univ.sigma fun j => Finset.range (w i j)

end BoundaryDomains.Bounds
