import Statement.Bounds.CertifiedFrames.FrameSearch
import Statement.Bounds.Spectra.RealAlgData

/-! # Entrywise meaning of a certified stream matrix and of its algebraic input -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Isolator Spectral Matrix

variable {d r : ℕ}

def Records (A : Grid d r) (P : Block ℂ d r) : Prop :=
  ∀ i j, (P i j).im = 0 ∧ Approximates (A i j) (P i j).re

def Input (C : Fin d → Fin d → Data) (P : Square d) : Prop :=
  ∀ i j, (P i j).im = 0 ∧ Oriented (C i j) (P i j).re

def residual (P : Square d) (i : Fin d) : Square d :=
  P - (P i i)⁻¹ • vecMulVec (P.col i) (star (P.col i))

def normalized (P : Square d) (i : Fin d) (v : Fin d) : ℂ :=
  (Real.sqrt (((P i i).re)⁻¹) : ℂ) * P v i

def firstColumn (w : Fin d → ℂ) (X : Block ℂ d r) : Block ℂ d (r+1) :=
  Matrix.of fun v => Fin.cons (w v) (X v)

def lift (B : Grid d r) (N : ℕ) : Block ℂ d r :=
  (mesh B N).map (Rat.castHom ℂ)

end BoundaryDomains.Bounds.FrameCode
