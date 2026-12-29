import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Anchors based at the first vertex and tests in squared distance -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

def sign (i : Bool) : ℝ := if i then -1 else 1

/-- The axes are the B differences from the first anchor. The labels use the same origin. -/
structure Chart (V : Type) (B : ℕ) where
  axis : Module.Basis (Fin B) ℝ (Space B)
  label : V → Bool → Space B

structure Points (V : Type) (B m : ℕ) where
  origin : Space m
  tip : Fin B → Space m
  data : V → Bool → Space m

variable {A : Chart V B} {Y : Points V B m}

def target (A : Chart V B) (b t : ℝ) (v w : V) (i j : Bool) :=
  ‖A.label v i - A.label w j‖^2 + 2*b^2*(1-sign i*sign j*t)

def change (A : Chart V B) (b : ℝ) (Y : Points V B m) (t : ℝ) (v w : V) (i j : Bool) :=
  ‖Y.data v i - Y.data w j‖^2 - target A b t v w i j

structure Anchored (A : Chart V B) (b : ℝ) (Y : Points V B m) : Prop where
  radius : ∀ i, ‖Y.tip i-Y.origin‖^2 = ‖A.axis i‖^2
  pairs : ∀ i j, ‖Y.tip i-Y.tip j‖^2 = ‖A.axis i-A.axis j‖^2
  first : ∀ v i, ‖Y.data v i-Y.origin‖^2 = ‖A.label v i‖^2 + b^2
  others : ∀ v i j, ‖Y.data v i-Y.tip j‖^2 = ‖A.label v i-A.axis j‖^2 + b^2
  opposite : ∀ v, ‖Y.data v false-Y.data v true‖^2 =
    ‖A.label v false-A.label v true‖^2 + 4*b^2

def Tested (A : Chart V B) (b : ℝ) (E : V → V → Prop) (M δ : V → V → ℝ)
    (s : V → V → Bool × Bool) (Y : Points V B m) : Prop :=
  Anchored A b Y ∧ ∀ v w, E v w →
    |change A b Y (M v w) v w (s v w).1 (s v w).2| ≤ δ v w

def Gram (E : V → V → Prop) (M δ : V → V → ℝ) (g : V → Space d) : Prop :=
  (∀ v, ‖g v‖ = 1) ∧ ∀ v w, E v w → |⟪g v,g w⟫_ℝ - M v w| ≤ δ v w

def gramOrders (E : V → V → Prop) (M δ : V → V → ℝ) : Set ℕ :=
  {d | ∃ g : V → Space d, Gram E M δ g}

def pointOrders (A : Chart V B) (b : ℝ) (E : V → V → Prop) (M δ : V → V → ℝ)
    (s : V → V → Bool × Bool) : Set ℕ :=
  {m | ∃ Y : Points V B m, Tested A b E M δ s Y}

def scale (b : ℝ) (δ : V → V → ℝ) := fun v w => 2*b^2*δ v w

end BoundaryDomains.Bounds.Anchor
