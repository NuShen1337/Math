import Statement.Foundations.FiniteTest.TableTests

/-! # Putting all table entries and edge factors in a common assignment -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def pack (T : Graph) (d : ℕ) (P : Table (Fin T.n) d)
    (L : Fin T.n → Fin T.n → Square d) (r : ℝ) : Assignment :=
  fun (k,a,b,i,j,c) =>
    if k = 0 then r else
    if h : a < T.n ∧ i < d ∧ j < d then
      let M := if k = 1 then P ⟨a,h.1⟩ else
        if hb : b < T.n then L ⟨a,h.1⟩ ⟨b,hb⟩ else 0
      let u := M ⟨i,h.2.1⟩ ⟨j,h.2.2⟩
      if c = 0 then u.re else u.im
    else 0

def factorAt (x : Assignment) (d : ℕ) (a b : ℕ) :=
  mat x d (gram a b)

def productAt (x : Assignment) (T : Graph) (d : ℕ) (a b : Fin T.n) :=
  decoded x T d a * decoded x T d b

end BoundaryDomains.FiniteTest
