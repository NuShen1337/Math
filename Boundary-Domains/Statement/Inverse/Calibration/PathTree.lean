import Statement.Inverse.SharedFrame.FrameIdeal

/-! # A rooted list of calibration edges, one per new coordinate -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

/-- An edge of the tree can use a reader in either direction.
The bit is the sign of the graph that must be orthogonal to the column. -/
structure Tree (f : Frame I J) where
  keep : Finset I
  base : I
  mem : base ∈ keep
  parent : I → I
  via : I → J
  bit : I → Bool
  height : I → ℕ
  prior : ∀ i ∈ keep, i ≠ base → parent i ∈ keep ∧ height i = height (parent i) + 1
  route : ∀ i ∈ keep, i ≠ base →
    (f.src (via i) = parent i ∧ f.tgt (via i) = i) ∨
    (f.tgt (via i) = parent i ∧ f.src (via i) = i)

variable {f : Frame I J}

def Tree.move (a : Tree f) (M : J → R) (i : I) : R :=
  signed (!(a.bit i)) (if f.src (a.via i)=a.parent i then M (a.via i) else star (M (a.via i)))

def Tree.walk (a : Tree f) (F : I → R) (M : J → R) : ℕ → I → R
  | 0, _ => F a.base
  | n+1,i => if i=a.base then F a.base else a.move M i * a.walk F M n (a.parent i)

def Tree.atAxis (a : Tree f) (F : I → R) (M : J → R) (i : I) :=
  a.walk F M (a.height i) i

def Tree.column (a : Tree f) (F : I → R) (M : J → R) :=
  ∑ i ∈ a.keep, a.atAxis F M i

def Tree.projection [Algebra ℂ R] (a : Tree f) (F : I → R) (M : J → R) :=
  (a.keep.card:ℂ)⁻¹ • (a.column F M * star (a.column F M))

end BoundaryDomains.Free
