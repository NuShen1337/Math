import Statement.Bounds.Anchors.AnchorData
import Statement.Bounds.Geometry.Definitions

/-! # Column labels and the full matrix of positive-sign distance changes -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

abbrev Index (r : V → ℕ) := Σ v, Fin (r v)

abbrev Projections (V : Type) (d : ℕ) := V → Block ℝ d d

def column (X : Block ℝ d k) (i : Fin k) : Space d :=
  WithLp.toLp 2 (X.col i)

def assemble (g : Index r → Space d) (v : V) : Block ℝ d (r v) :=
  Matrix.of fun i j => g ⟨v,j⟩ i

def mark (A : Chart (Index r) B) (b : ℝ) (Y : Points (Index r) B m)
    (v w : V) : Block ℝ (r v) (r w) :=
  Matrix.of fun i j => change A b Y 0 ⟨v,i⟩ ⟨w,j⟩ false false

def Marked (A : Chart (Index r) B) (b : ℝ) (Y : Points (Index r) B m) : Prop :=
  Anchored A b Y ∧ ∀ v i j, i ≠ j → mark A b Y v v i j = 0

def Represents (A : Chart (Index r) B) (b : ℝ) (Y : Points (Index r) B m)
    (P : Projections V d) : Prop :=
  ∃ X : ∀ v, Block ℝ d (r v), (∀ v, (X v)ᴴ*X v = 1) ∧
    (∀ v, X v*(X v)ᴴ = P v) ∧
    ∀ v w, mark A b Y v w = (-2*b^2) • ((X v)ᴴ * X w)

end BoundaryDomains.Bounds.Anchor
