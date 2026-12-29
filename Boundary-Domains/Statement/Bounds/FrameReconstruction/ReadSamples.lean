import Statement.Bounds.FrameReconstruction.LaplaceGram

/-! # Determining the rank and calculating a rational matrix from the input codes -/

namespace BoundaryDomains.Bounds.FrameCode

variable {d : ℕ}

def readRank (A : Grid d d) : ℕ :=
  (round (∑ i, A i i (4*d))).toNat

def calculate (C : Fin d → Fin d → Isolator.Data)
    (h : Ready (readRank (oracle C)) (oracle C)) (N : ℕ) : Block ℚ d d :=
  output (oracle C) h N

end BoundaryDomains.Bounds.FrameCode
