import Statement.Foundations.Experiments.Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Even and odd positions on a cycle of length 2k+1 -/

noncomputable section
namespace BoundaryDomains.Cycle

open Matrix Real
open scoped Real

abbrev Vertex (k : ℕ) := Fin (k+1) ⊕ Fin k

/-- Each undirected edge occurs once. The last edge joins the two even ends. -/
def edges (k : ℕ) : Vertex k → Vertex k → Prop
  | .inr j, .inl i => i = j.castSucc ∨ i = j.succ
  | .inl i, .inl j => i = 0 ∧ j = Fin.last k
  | _,_ => False

def jump (k : ℕ) : ℝ := Real.sin (π/(2*(2*(k:ℝ)+1)))

def step (k : ℕ) : ℝ := (k:ℝ)*π/(2*(k:ℝ)+1)

def direction (k : ℕ) : Vertex k → ℝ
  | .inl i => 2*(i.val:ℝ)*step k
  | .inr j => (2*(j.val:ℝ)+1)*step k

def ray (θ : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  fun i _ => if i = 0 then Real.cos θ else Real.sin θ

def plane (k : ℕ) (v : Vertex k) : Square 2 :=
  ray (direction k v) * (ray (direction k v))ᴴ

def independent (k d : ℕ) : Table (Vertex k) d
  | .inl _ => 0
  | .inr _ => 1

end BoundaryDomains.Cycle
