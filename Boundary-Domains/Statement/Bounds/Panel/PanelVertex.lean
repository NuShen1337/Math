import Statement.Bounds.Panel.PanelData
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Axis labels, private tests and the two visible endpoints of each reader -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

structure Diagram (I R K : Type) where
  fromAxis : R → I
  toAxis : R → I
  apart : ∀ r, fromAxis r ≠ toAxis r
  exclude : I → K → Prop
  requirePort : R → Bool → K → Prop

abbrev Link (I R K : Type) := R ⊕ I ⊕ K

abbrev Fresh := {v : Vertex // v ≠ src ∧ v ≠ dst}

abbrev Node (I R K : Type) := (Option I ⊕ K) ⊕ (Link I R K × Fresh)

def rail (i : Option I) : Node I R K := .inl (.inl i)

def test (j : K) : Node I R K := .inl (.inr j)

def first (D : Diagram I R K) : Link I R K → Option I ⊕ K
  | .inl r => .inl (some (D.fromAxis r))
  | .inr (.inl i) => .inl (some i)
  | .inr (.inr j) => .inr j

def lastAxis (D : Diagram I R K) : Link I R K → Option I
  | .inl r => some (D.toAxis r)
  | .inr _ => none

def place (D : Diagram I R K) (l : Link I R K) (v : Vertex) : Node I R K :=
  if h : v = src then .inl (first D l) else
    if g : v = dst then rail (lastAxis D l) else .inr (l,⟨v,h,g⟩)

def answer (r : R) (σ : Bool) : Node I R K :=
  .inr (.inl r,⟨out σ,by constructor <;> simp [src,dst,out]⟩)

def install (P : Table (Option I) d) (T : Table K d) (W : Link I R K → Table Vertex d) :
    Table (Node I R K) d :=
  Sum.elim (Sum.elim P T) (fun p => W p.1 p.2.val)

end BoundaryDomains.Bounds.Panels
