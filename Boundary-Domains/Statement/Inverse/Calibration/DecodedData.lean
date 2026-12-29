import Statement.Inverse.Repair.FrameData

/-! # A single collection of axes, tests and reader unitaries -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

structure Decoded (L : J → Row V) (m : ℕ) where
  axes : Axes (11*m) m
  maps : Core L → Forms.Frame m
  test : Trial L → Block ℂ (11*m) m
  ortho : Orthogonal axes
  iso : ∀ u, (test u)ᴴ * test u = 1

structure Accurate (P : Table (Node L) (11*m)) (a : Allowance) (j : J)
    (Y : Decoded L m) : Prop where
  axis : ∀ i, Near a 102701 (spaces Y.axes i) (P (mainAxis i))
  port : ∀ r, activeReader L j r → ∀ s, Near a 1200021
    (onAxes (setup L) Y.maps Y.axes r s) (P (mainPort r s))
  trial : ∀ u, activeTest L j u → Near a 102701 (plane (Y.test u)) (P (testSite u))

end BoundaryDomains.Compiler
