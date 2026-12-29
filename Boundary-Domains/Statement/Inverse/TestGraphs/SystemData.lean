import Statement.Inverse.Compiler.MarkData
import Statement.Foundations.Groups.GroupData

/-! # Main readers, private frames and their incidence constraints -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

structure Tests (R K : Type) where
  pair : R → AxisPair
  support : K → Finset Axis
  ports : K → Finset (R × Bool)

abbrev Hold (R K : Type) := R ⊕ (K × Fin 10)

abbrev Control (R K : Type) := Site (Hold R K) (Option K)

abbrev ControlMark (R K : Type) := Mark (Hold R K) (Option K)

variable {R K : Type}

def privatePair (a : Fin 10) : AxisPair := ⟨0,a.succ,Fin.succ_ne_zero a |>.symm⟩

def Tests.layout (S : Tests R K) : Layout (Hold R K) (Option K) where
  host := Sum.elim (fun _ => none) (fun x => some x.1)
  pair := Sum.elim S.pair (fun x => privatePair x.2)

def mainAxis (i : Axis) : Control R K := rail none i

def testSite (u : K) : Control R K := rail (some u) 0

def mainPort (r : R) (s : Bool) : Control R K := port (Sum.inl r) s

def Tests.ban (S : Tests R K) (u : K) (x : Control R K) : Prop :=
  (∃ i ∉ S.support u, x = mainAxis i) ∨
  (∃ rs ∈ S.ports u, x = mainPort rs.1 rs.2)

def Tests.control (S : Tests R K) (x y : Control R K) : Prop :=
  S.layout.edge x y ∨ ∃ u, y = testSite u ∧ S.ban u x

def onAxes (S : Tests R K) (U : R → Forms.Frame m) (Z : Axes d m) (r : R) (s : Bool) :=
  axisGraph Z (S.pair r).src (S.pair r).dst (U r).val s

def assignReaders (U : R → Forms.Frame m) : Hold R K → Forms.Frame m :=
  Sum.elim U (fun _ => 1)

end BoundaryDomains.Compiler
