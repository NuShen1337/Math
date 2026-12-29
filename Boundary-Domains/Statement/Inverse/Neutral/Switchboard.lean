import Statement.Inverse.Neutral.TrajectoryData

/-! # Pairing low and high readings on eight-dimensional sites -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

abbrev LocalBlock := Matrix PairSite PairSite ℚ

def low (i : Fin n) : Fin n := ⟨i.val/2,by omega⟩

def high (i : Fin n) : Fin n := ⟨n-1-i.val/2,by omega⟩

def shuffle (b : Bool) (i : Fin n) : Fin n :=
  if decide (i.val % 2 = 0) = b then low i else high i

def scalarSites (v : Fin n → ℚ) : SiteMatrix n :=
  blockDiagonal (fun i => v i • (1 : LocalBlock))

def display (v : Fin n → ℚ) := sitesMap n (scalarSites v)

def rotor : LocalBlock :=
  fromBlocks 0 (1 : Matrix (Fin 4) (Fin 4) ℚ) (-1) 0

def localTurn (i : Fin n) : LocalBlock := if i.val % 2 = 0 then 1 else rotor

def coins (n : ℕ) := sitesMap n (blockDiagonal localTurn)

def straight (i : Fin n) : LocalBlock := (1/2:ℚ) • (localTurn i + (localTurn i)ᵀ)
def crossed (i : Fin n) : LocalBlock := (1/2:ℚ) • (localTurn i - (localTurn i)ᵀ)

end BoundaryDomains.Clock
