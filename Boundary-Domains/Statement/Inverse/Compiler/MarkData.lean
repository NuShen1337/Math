import Statement.Inverse.Compiler.LayoutData

/-! # Naming every clique without identifying its different readers -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

abbrev Site (R K : Type) := (K × Axis) ⊕ (R × NewAnswer)

abbrev Mark (R K : Type) := K ⊕ (R × Extra)

structure Layout (R K : Type) where
  host : R → K
  pair : R → AxisPair

variable {R K : Type}

def rail (k : K) (i : Axis) : Site R K := .inl (k,i)

def arm (r : R) (a : NewAnswer) : Site R K := .inr (r,a)

def Layout.atReader (D : Layout R K) (r : R) : Reader.Vertex → Site R K :=
  combine (D.pair r) (rail (D.host r)) (arm r)

def port (r : R) (s : Bool) : Site R K := output (arm r) s

def basePair : AxisPair := ⟨0,1,by decide⟩

def Layout.label (D : Layout R K) : Mark R K → Reader.Slot → Site R K
  | .inl k => rail k ∘ basePair.place
  | .inr (r,q) => D.atReader r ∘ Reader.block q.1

def Layout.edge (D : Layout R K) (a b : Site R K) : Prop :=
  (∃ k i j, i ≠ j ∧ a = rail k i ∧ b = rail k j) ∨
  ∃ r x y, Reader.edge x y ∧ a = D.atReader r x ∧ b = D.atReader r y

def install (X : K → Table Axis d) (Y : R → Table NewAnswer d) : Table (Site R K) d
  | .inl (k,i) => X k i
  | .inr (r,a) => Y r a

end BoundaryDomains.Compiler
