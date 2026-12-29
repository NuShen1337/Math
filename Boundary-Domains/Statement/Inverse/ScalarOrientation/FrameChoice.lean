import Statement.Inverse.BlockRanks.RankTower

/-! # Coordinate isometries onto corners of relative size at least one half -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

structure FrameChoice (D : Tower) where
  size : D.index → ℕ
  upper : ∀ i, size i ≤ D.ord i
  twice : ∀ i, D.ord i ≤ 2 * size i
  basis : ∀ i, Block ℂ (D.ord i) (size i)
  iso : ∀ i, (basis i)ᴴ * basis i = 1

abbrev FrameChoice.target (F : FrameChoice D) : Tower :=
  ⟨D.index,F.size,fun i => by have := F.twice i; have := D.pos i; omega,D.ω⟩

def FrameChoice.projection (F : FrameChoice D) : D.Rows :=
  fun i => F.basis i * (F.basis i)ᴴ

def FrameChoice.read (F : FrameChoice D) (A : D.Rows) : F.target.Rows :=
  fun i => (F.basis i)ᴴ * A i * F.basis i

def conjugateRows (A : D.Rows) : D.Rows := fun i => ((A i)ᴴ)ᵀ

def FrameChoice.oriented (F : FrameChoice D) (bar : Bool) (A : D.Rows) : F.target.Rows :=
  if bar then conjugateRows (F.read A) else F.read A

end BoundaryDomains.RankRing
