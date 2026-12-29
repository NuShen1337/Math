import Statement.Inverse.BlockRanks.RankTower
import Theoretical.Inverse.BlockRanks.FlatProduct
import Theoretical.Inverse.BlockRanks.FlatRepeat

/-! # Coordinate evaluation of block operations in the unrestricted product -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower}

theorem panel_image (A : Matrix I J D.Rows) (i : D.index) :
    panel A i = A.map (Pi.evalRingHom (fun j => Square (D.ord j)) i) := by
  rfl

theorem panel_mul [Fintype J] (A : Matrix I J D.Rows) (B : Matrix J K D.Rows) (i : D.index) :
    flat (panel (A*B) i) = flat (panel A i)*flat (panel B i) := by
  rw [panel_image,panel_image,panel_image,Matrix.map_mul,flat_mul]

theorem panel_star (A : Matrix I J D.Rows) (i : D.index) :
    flat (panel Aᴴ i) = (flat (panel A i))ᴴ := by
  rfl

theorem panel_one [DecidableEq I] (D : Tower) (i : D.index) :
    flat (panel (1 : Matrix I I D.Rows) i) = 1 := by
  rw [panel_image,Matrix.map_one _ (map_zero _) (map_one _),flat_one]

theorem panel_copies (k : ℕ) (A : Matrix I J D.Rows) (i : D.index) :
    panel (copies k A) i = copies k (panel A i) := by
  rw [panel_image,panel_image,copies,copies,Matrix.blockDiagonal_map _ _ (map_zero _)]

end BoundaryDomains.RankRing
