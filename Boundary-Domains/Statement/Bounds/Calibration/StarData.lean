import Statement.Bounds.Calibration.AlgebraData
import Statement.Bounds.Panel.PanelDisplay

/-! # Rooted column constraints and the extra edge in a multiplication triangle -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

abbrev Arc (I : Type) := {a : I × I // a.1 ≠ a.2}

abbrev Port (I L : Type) := Arc I × L

def arc {i j : I} (h : i ≠ j) : Arc I := ⟨(i,j),h⟩

abbrev Meters (I L : Type) (s : ℕ) := Arc I → L → Square s

structure Script (I L K : Type) where
  root : K → I
  branch : K → I → Option (Bool × L)
  clear : ∀ j, branch j (root j) = none
  extra : Port I L → K → Prop

def diagram (S : Script I L K) : Diagram I (Port I L) K where
  fromAxis r := r.1.val.1
  toAxis r := r.1.val.2
  apart r := r.1.property
  exclude i j := i ≠ S.root j ∧ S.branch j i = none
  requirePort r σ j :=
    (r.1.val.1 = S.root j ∧ S.branch j r.1.val.2 = some (!σ,r.2)) ∨ (σ = true ∧ S.extra r j)

def shape (S : Script I L K) (M : Meters I L s) (j : K) : Option I → Square s
  | none => 0
  | some i => if h : S.root j = i then 1 else
    match S.branch j i with
    | none => 0
    | some (σ,a) => Reader.flip σ (M (arc h) a)

def lengthOf [Fintype I] (S : Script I L K) (j : K) : ℕ :=
  1 + ∑ i, if S.branch j i = none then 0 else 1

def obeys (S : Script I L K) (M : Meters I L s) : Prop :=
  ∀ (r : Port I L) j, S.extra r j →
    shape S M j (some r.1.val.2) = M r.1 r.2 * shape S M j (some r.1.val.1)

def arrowTable (Z : Option I → Block ℂ d s) (M : Meters I L s) : Table (Port I L) d :=
  fun r => transport (Z (some r.1.val.1)) (Z (some r.1.val.2)) (M r.1 r.2)

end BoundaryDomains.Bounds.Panels
