import Statement.Bounds.Spectra.LossData

/-! # One edge with a rotating rank-one projection -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Matrix Finset Plateau
open scoped Matrix
variable {x t : ℝ}

def firstAxis : Block ℂ 2 1 := Matrix.of fun i _ => if i = 0 then 1 else 0

def movingAxis (x : ℝ) : Block ℂ 2 1 :=
  Matrix.of fun i _ => if i = 0 then (x:ℂ) else ((Real.sqrt (1-x^2)):ℂ)

def linePair (x : ℝ) : Table Bool 2
  | false => firstAxis*firstAxisᴴ
  | true => movingAxis x * (movingAxis x)ᴴ

def lineEdge (u v : Bool) : Prop := u = false ∧ v = true

end BoundaryDomains.Bounds.Loss
