import Statement.Bounds.FixedPoint.PreferenceData
import Mathlib.Data.Prod.Lex

/-! # A finite grid of subprobabilities with coordinates breaking ties -/

noncomputable section
namespace BoundaryDomains.Bounds.Preference

open Finset
open scoped Classical

variable {I T : Type} {L : Type} [LinearOrder L] {u : I → T → L} {c : T → I}
  {X Y : Finset T} {C D : Finset I} {a b i j : I} {x y : T}
open Filter Topology
variable [Fintype I] {n : ℕ}

abbrev Mesh (I : Type) [Fintype I] (n : ℕ) :=
  {z : I → Fin (n+1) // ∑ i, (z i).val ≤ n}

def priority (i : I) (x : Mesh I n) : ℕ ×ₗ Fin (Fintype.card (Mesh I n)) :=
  toLex ((x.val i).val,Fintype.equivFin (Mesh I n) x)

def point (x : Mesh I n) (i : I) : ℝ := (x.val i).val/(n:ℝ)

end BoundaryDomains.Bounds.Preference
