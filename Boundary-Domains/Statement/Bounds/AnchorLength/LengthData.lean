import Statement.Bounds.Anchors.AnchorData

/-! # Relative length tests with prescribed anchor pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

/-- Symmetric relative tolerances on lengths of tested data pairs.
All anchor coordinates and antipodal pairs remain exact. -/
def lengthOrders (A : Chart V B) (b : ℝ) (E : V → V → Prop) (M ε : V → V → ℝ)
    (s : V → V → Bool × Bool) : Set ℕ :=
  {m | ∃ Y : Points V B m, Anchored A b Y ∧ ∀ v w, E v w →
    let i := (s v w).1
    let j := (s v w).2
    let x := Real.sqrt (target A b (M v w) v w i j)
    ‖Y.data v i-Y.data w j‖ ∈ Set.Icc ((1-ε v w)*x) ((1+ε v w)*x)}

/-- Keep the first sign positive and match the sign of the inner product. -/
def radialSigns (M : V → V → ℝ) :=
  fun v w => (false,decide (M v w < 0))

end BoundaryDomains.Bounds.Anchor
