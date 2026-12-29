import Statement.Foundations.Saturation.AnswerTable

/-! # The graph on surviving answers without an additional question -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

variable (G : Arena m n)

def Arena.allowed (x : Fin m) : Finset (Fin n) :=
  univ.filter fun a => ¬G.rejects x x a a

def Arena.vertices : Finset (Fin m × Fin n) :=
  univ.filter fun u => u.2 ∈ G.allowed u.1

def Arena.trimmed : SimpleGraph G.vertices :=
  G.graph.comap (fun u => some u.val)

def Arena.padZeros (U : Table G.vertices d) : Table (Fin m × Fin n) d :=
  fun u => if h : u ∈ G.vertices then U ⟨u,h⟩ else 0

end BoundaryDomains.Saturation
