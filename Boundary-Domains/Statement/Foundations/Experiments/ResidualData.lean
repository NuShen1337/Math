import Statement.Foundations.Experiments.Definitions

/-! # The two normalizations of the vertex residual -/

noncomputable section
namespace BoundaryDomains.Residual

open scoped Classical
variable {d : ℕ} {V : Type*}

def half (U : Square d) : Square d := (2:ℂ)⁻¹ • (1-U)

/-- This is 2p - p² for p = (1+U)/2. -/
def corrected (U : Square d) : Square d := 1 - half U * half U

def reflect (P : Square d) : Square d := P+P-1

/-- Vertex term I-U in Volume I and (I-U)/2 in Volume II. -/
def vertex (whole : Bool) (U : Square d) : Square d :=
  if whole then 1-U else half U

def loss [Fintype V] (E : V → V → Prop) (whole : Bool) (z : ℝ)
    (U : Table V d) : ℕ :=
  (∑ v, badCount (vertex whole (U v)) z) +
    ∑ v, ∑ u, if E u v then badCount (corrected (U u)*corrected (U v)) z else 0

def prices [Fintype V] (F : Coeff) (E : V → V → Prop) (whole : Bool) (d : ℕ) (z : ℝ) :
    Set ℝ :=
  {s | ∃ U : Table V d, (∀ v, U v ∈ unitary (Square d)) ∧ (∀ v i j, F.admits (U v i j)) ∧
       (loss E whole z U : ℝ)/d = s}

end BoundaryDomains.Residual
