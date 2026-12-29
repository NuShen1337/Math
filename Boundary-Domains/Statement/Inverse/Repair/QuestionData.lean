import Statement.Inverse.Repair.PartitionData

/-! # Nearness of two copies of a filler and the forbidden products -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

abbrev Panels (d : ℕ) := Reader.Prompt → Table Reader.Slot d

def active (W : Panels d) (s : Reader.Prompt) : Reader.Question d := W s ∘ Sum.inl

def sector (W : Panels d) (s : Reader.Prompt) := Reader.corner (W s ∘ Sum.inr)

def firstAxis (W : Panels d) (s : Bool) := active W .r₁ (s,false)

def middle (W : Panels d) := Reader.sign (active W .c₂) .snd

def selected (W : Panels d) (s : Bool) := active W .c₂ (false,s)

structure Related (a : Allowance) (W : Panels d) : Prop where
  resolution : ∀ s, Reader.Resolution (sector W s) (active W s)
  spares : ∀ s t i, Near a 42 (W s (.inr i)) (W t (.inr i))
  forbidden : ∀ c ∈ Reader.contacts, ∀ s t u,
    Near a 43 (active W c.row (position c.left s t) *
      active W c.column (position c.right (!s) u)) 0

end BoundaryDomains.Compiler
