import Statement.Bounds.Anchors.SignData

/-! # Opposite coordinate pairs and the centered simplex in the coordinate hyperplane -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

abbrev Coord (χ L : ℕ) := (Fin χ × Bool) × Fin L × Bool

abbrev Row (ι : Type) := EuclideanSpace ℝ ι

def pattern (p : Fin χ × Bool) (x : Word L) : Row (Coord χ L) :=
  WithLp.toLp 2 fun i => if i.1 = p then sign (x i.2.1)*sign i.2.2 else 0

def tag (p : Fin χ × Bool) (x : Word L) :=
  (Real.sqrt (2*L))⁻¹ • pattern p x

variable {ι : Type} [Fintype ι]

def ones (ι : Type) [Fintype ι] : Row ι := WithLp.toLp 2 fun _ => 1

def plane (ι : Type) [Fintype ι] := (ℝ ∙ ones ι)ᗮ

def centered (i : ι) : Row ι :=
  EuclideanSpace.single i 1 - (Fintype.card ι:ℝ)⁻¹ • ones ι

def vertex (B : ℕ) (i : ι) : Row ι :=
  Real.sqrt ((Fintype.card ι:ℝ)/B) • centered i

end BoundaryDomains.Bounds.Anchor
