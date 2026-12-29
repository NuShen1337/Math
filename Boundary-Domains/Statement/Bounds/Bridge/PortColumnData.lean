import Statement.Bounds.Bridge.DistanceTests
import Statement.Bounds.Sparse.WeightData
import Statement.Bounds.Anchors.MarkBlocks

/-! # Keeping just corresponding columns on soft edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

def hardSet (G : Test V 2 21) (u : V) := insert u ((G.adj u).filter fun v => G.fixed u v = true)

def colAdj (G : Test V 2 21) (u : V × Fin r) :=
  ((hardSet G u.1 ×ˢ univ) ∪ ((Bridge.soft G u.1) ×ˢ {u.2})).erase u

def lifts (G : Test V 2 21) (H : Test (V × Fin r) (2*r) (2*r-1+20)) : Prop :=
  (∀ u, H.adj u = colAdj G u) ∧ (∀ u v, H.fixed u v = (decide (u.1 = v.1) || G.fixed u.1 v.1))

def tolerance (H : Test (V × Fin r) (2*r) (2*r-1+20)) (e : ℝ) (u v : V × Fin r) :=
  if H.fixed u v then 0 else e

def splitFrame (x : V → Block ℝ n r) (u : V × Fin r) := column (x u.1) u.2

def bundle (g : V × Fin r → Space m) (u : V) : Block ℝ m r :=
  assemble (r := fun _ : V => r) (fun a => g (a.1,a.2)) u

def dimSet (H : Test (V × Fin r) (2*r) (2*r-1+20)) (x : V → Block ℝ n r) (Φ e : ℝ) :=
  distances H (targetGram (splitFrame x)) (tolerance H e) (width Φ) (height Φ)

end BoundaryDomains.Bounds.Port
