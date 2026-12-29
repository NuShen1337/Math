import Statement.Inverse.Dimension.RankData
import Statement.Foundations.Reader.ReaderGraph

/-! # Answer events for a four-axis reader in either tracial model -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

abbrev Quad (R : Type) := Answer → R

abbrev Board (R : Type) := Prompt → Quad R

def pick (F : Quad R) (c : Cell) (s : Bool) : R :=
  F (position c s false) + F (position c s true)

def mark (F : Quad R) (c : Cell) : R := pick F c false - pick F c true

def mass (F : Quad R) : R := ∑ a, F a

def conflict (F : Board R) : Prop :=
  ∀ k ∈ contacts, ∀ s t u, F k.row (position k.left s t) * F k.column (position k.right (!s) u) = 0

end BoundaryDomains.Free
