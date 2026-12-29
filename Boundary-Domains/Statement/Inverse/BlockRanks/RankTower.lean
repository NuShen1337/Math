import Statement.Inverse.BlockRanks.BlockData
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Arbitrary orders and normalized block counts along an ultrafilter -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

structure Tower where
  index : Type
  ord : index → ℕ
  pos : ∀ i, 0 < ord i
  ω : Ultrafilter index

abbrev Tower.Rows (D : Tower) := ∀ i, Square (D.ord i)

def Tower.null (D : Tower) (A : D.Rows) : Prop :=
  Tendsto (fun i => ((A i).rank:ℝ)/D.ord i) (D.ω : Filter D.index) (𝓝 0)

def panel {D : Tower} (A : Matrix I J D.Rows) (i : D.index) : Grid I J (D.ord i) :=
  Matrix.of fun x y => A x y i

def count {D : Tower} [Fintype J] (A : Matrix I J D.Rows) (i : D.index) : ℝ :=
  ((flat (panel A i)).rank : ℝ)/D.ord i

end BoundaryDomains.RankRing
