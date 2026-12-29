import Statement.Inverse.AverageOrders.MultiplierData
import Statement.Foundations.Coefficients.EntriesData
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Signed matrices for the rational and Gaussian rational lifts -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

open scoped Kronecker

def tensor (A : Square m) (B : Square n) : Square (m*n) :=
  reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

def spin : Square 2 := !![0,1;-1,0]
def flip : Square 2 := !![0,1;1,0]
def axis : Square 2 := !![1,0;0,-1]

def oriented (A : Square d) := tensor A axis

def fourth (d : ℕ) := tensor (1 : Square d) spin

def realTriple : Fin 3 → Square (2*2) :=
  ![tensor spin (1 : Square 2),tensor axis spin,tensor flip spin]

def imaginaryTriple : Fin 3 → Square 2 :=
  ![spin, Complex.I • axis, Complex.I • flip]

def extendTriple (g : Fin 3 → Square d) : Fin 4 → Square (d*2) :=
  ![oriented (g 0),oriented (g 1),oriented (g 2),fourth d]

def skewTensor (H : Fin 4 → Square d) (g : Fin 4 → Square k) :=
  tensor (H 0) (g 0) + tensor (H 1) (g 1) + tensor (H 2) (g 2) + tensor (H 3) (g 3)

end BoundaryDomains.Factor
