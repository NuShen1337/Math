import Statement.Inverse.Repair.PartitionData
import Statement.Foundations.Coefficients.EntriesData

/-! # Field coordinates for a repaired system of questions -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {R K : Type}

structure FieldBundle (F : Coeff) (D : Layout R K) (P : Table (Site R K) d) (m : ℕ) where
  frames : Choices R K d
  axes : K → Axes d m
  repaired : Repairs D P 0 frames
  orthogonal : ∀ k, Orthogonal (axes k)
  axisField : ∀ k i, Entries F (axes k i)
  extraField : ∀ r q i, Entries F (frames.extra r q i)
  balanced : ∀ (k : K) (a : Allowance) (i : Axis),
    |((frames.base k i).rank:ℝ)-m| ≤ 2*a.charge 25670 →
      Near a 102680 (spaces (axes k) i) (frames.base k i)

end BoundaryDomains.Compiler
