import Statement.Inverse.BinaryContexts.SignSystem
import Statement.Foundations.Coefficients.EntriesData

/-! # Joint spectral atoms over the original coefficient field -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}

def Questions.atom (D : Questions C V) (X : Table V d) (c : C)
    (a : Fin (D.width c) → Bool) : Square d :=
  (List.ofFn fun i => spectral 1 (X (D.name c i)) (a i)).prod

def Questions.realize (D : Questions C V) (X : Table V d) : Table D.Vertex d :=
  fun u => D.atom X u.1 u.2.val

structure Model (D : Questions C V) (F : Coeff) (X : Table V d) : Prop where
  operator : ∀ v, Symmetry 1 (X v)
  field : ∀ v, Entries F (X v)
  commute : ∀ c i j, X (D.name c i)*X (D.name c j) = X (D.name c j)*X (D.name c i)
  forbidden : ∀ c a, D.accepts c a = false → D.atom X c a = 0

end BoundaryDomains.Binary
